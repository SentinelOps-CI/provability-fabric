// SPDX-License-Identifier: Apache-2.0
// Standalone Relacy model of the sidecar slot protocol. Run only under
// Relacy's cooperative scheduler. Plain counters are observer state and
// introduce no synchronization between operations.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>
#include <relacy/relacy.hpp>

namespace {
using Word = std::size_t;
using Row = std::vector<unsigned>;
std::vector<Row> oracle;
unsigned limit, initial;
constexpr Word origin = std::numeric_limits<Word>::max() - 1;

struct Exchange : rl::test_suite<Exchange, 2> {
    rl::atomic<bool> held;

    void before() { held($).store(false, rl::mo_relaxed); }

    void thread(unsigned) {
        if (!held($).exchange(true, rl::mo_acquire))
            held($).store(false, rl::mo_release);
    }

    void after() { RL_ASSERT(!held($).exchange(true, rl::mo_acquire)); }
};

// A single registration bit with one publisher. The rejected alternative
// reads the bit without writing it, allowing both observers to miss.
template<bool read_only>
struct Wake : rl::test_suite<Wake<read_only>, 2,
    read_only ? rl::test_result_user_assert_failed : rl::test_result_success> {
    rl::atomic<unsigned> idle, tail;
    unsigned wake = 0, visible = 0;

    void before() {
        idle($).store(0, rl::mo_relaxed);
        tail($).store(0, rl::mo_relaxed);
    }

    void thread(unsigned id) {
        if (id == 0) {
            tail($).store(1, rl::mo_release);
            wake = read_only ? idle($).load(rl::mo_seq_cst)
                             : idle($).fetch_or(0, rl::mo_seq_cst);
        } else {
            idle($).fetch_or(1, rl::mo_seq_cst);
            visible = tail($).load(rl::mo_acquire);
        }
    }

    void after() { RL_ASSERT(wake || visible); }
};

// Observe invocation and return without introducing an artificial
// happens-before edge. The oracle requires a witness respecting the
// scheduler's non-overlapping calls, even across unsynchronized threads.
struct Ring : rl::test_suite<Ring, 4> {
    rl::atomic<Word> head, tail;
    rl::atomic<bool> held[4];
    rl::var<unsigned> slots[4];
    unsigned clock = 0;
    unsigned start[4]{}, finish[4]{}, reply[4]{};

    void before() {
        head($).store(origin, rl::mo_relaxed);
        tail($).store(origin + initial, rl::mo_relaxed);
        for (unsigned i = 0; i <= limit; ++i) {
            held[i]($).store(false, rl::mo_relaxed);
            slots[(origin + i) & limit]($) = i < initial ? 10 + i : 0;
        }
    }

    void thread(unsigned id) {
        start[id] = ++clock;
        const bool push = id < 2;
        auto& cursor = push ? tail : head;
        for (;;) {
            Word pos = cursor($).load(rl::mo_acquire);
            Word index = pos & limit;
            if (!held[index]($).exchange(true, rl::mo_acquire)) {
                if (cursor($).load(rl::mo_acquire) == pos) {
                    if (push) {
                        Word front = head($).load(rl::mo_acquire);
                        if (limit && pos - front >= limit) {
                            Word oldest = front & limit;
                            if (oldest == index || held[oldest]($).exchange(true, rl::mo_acquire)) {
                                held[index]($).store(false, rl::mo_release);
                                rl::yield(1, $);
                                continue;
                            }
                            bool changed = head($).load(rl::mo_acquire) != front;
                            held[oldest]($).store(false, rl::mo_release);
                            if (changed) {
                                held[index]($).store(false, rl::mo_release);
                                rl::yield(1, $);
                                continue;
                            }
                        }
                        if (pos - front < limit) {
                            RL_ASSERT(slots[index]($) == 0);
                            slots[index]($) = id + 1;
                            reply[id] = 1;
                        }
                    } else if (tail($).load(rl::mo_acquire) != pos) {
                        reply[id] = slots[index]($);
                        RL_ASSERT(reply[id] != 0);
                        slots[index]($) = 0;
                    }
                    if (reply[id]) cursor($).store(pos + 1, rl::mo_release);
                    held[index]($).store(false, rl::mo_release);
                    finish[id] = ++clock;
                    return;
                }
                held[index]($).store(false, rl::mo_release);
            }
            rl::yield(1, $);
        }
    }

    void after() {
        Word h = head($).load(rl::mo_acquire);
        Word count = tail($).load(rl::mo_acquire) - h;
        RL_ASSERT(count <= limit);
        for (unsigned i = 0; i <= limit; ++i) {
            RL_ASSERT(!held[i]($).load(rl::mo_acquire));
            RL_ASSERT((slots[(h+i) & limit]($) != 0) == (i < count));
        }
        for (const auto& row : oracle) {
            if (row[0] != limit || row[1] != initial || row.size() != 10 + count)
                continue;
            bool ok = true;
            for (unsigned i = 0; i < 4; ++i) {
                ok &= row[6+i] == reply[i];
                for (unsigned j = i+1; j < 4; ++j)
                    ok &= start[row[2+i]] < finish[row[2+j]];
            }
            for (Word i = 0; i < count; ++i)
                ok &= row[10+i] == slots[(h+i) & limit]($);
            if (ok) return;
        }
        RL_ASSERT(false);
    }
};
}

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string(argv[1]) != "--deep")) return 2;
    std::ifstream input("runtime/sidecar-watcher/fifo-concurrent.csv");
    for (std::string line; std::getline(input, line);) {
        std::replace(line.begin(), line.end(), ',', ' ');
        std::istringstream values(line);
        Row row;
        for (unsigned n; values >> n;) row.push_back(n);
        if (!values.eof() || row.size() < 10 || row.size() > 13) return 2;
        std::array<unsigned,4> order{};
        std::copy_n(row.begin()+2, 4, order.begin());
        std::sort(order.begin(), order.end());
        if (order != std::array<unsigned,4>{0,1,2,3}) return 2;
        oracle.push_back(row);
    }
    if (oracle.size() != 168) return 2;
    rl::test_params full;
    full.search_type = rl::sched_full;
    if (!rl::simulate<Exchange>(full) || !rl::simulate<Wake<false>>(full)) return 1;
    std::cout << "Negative control: expect a missed wake with a read-only probe" << std::endl;
    if (!rl::simulate<Wake<true>>(full)) return 1;
    std::cout << "Negative control detected" << std::endl;
    for (unsigned size : {0u, 1u, 3u}) {
        limit = size;
        for (initial = 0; initial <= limit; ++initial) {
            std::cout << "limit=" << limit << " initial=" << initial << std::endl;
            rl::test_params p;
            p.search_type = rl::sched_bound;
            p.context_bound = argc == 2 ? 2 : 1;
            if (!rl::simulate<Ring>(p)) return 1;
            rl::test_params random;
            random.iteration_count = 100000;
            if (!rl::simulate<Ring>(random)) return 1;
        }
    }
}
