# Experimental serialized FIFO

This candidate is not a production replacement for the current Crossbeam FIFO.
It provides the same bounded FIFO ownership semantics with a preallocated
VecDeque, one acquire CAS, and a release-store RAII guard. Access is serialized,
so a preempted holder delays all other threads. It does not meet a lock-free
progress specification. The small unsafe boundary is documented in the module;
bounded tests are not a proof of memory safety or all concurrent schedules.

Acceptance evidence: exhaustive 10-operation sequential traces at six capacities,
ownership checks, a bounded independent linearizability checker on 256 recorded
three-thread histories (plus an impossible-history mutation control), one- and
four-consumer exact-once delivery workloads, and 31 fresh plus 31 warm paired
measurements per runner with original 100,000-operation workload and 1 ms
threshold. No sampling selection, hardware filtering, threshold relaxation or
production gate substitution. The experimental job fails if any fresh candidate
sample misses the original threshold. A passing job does not authorize
substitution: progress semantics, unsafe review, contention behavior and
representative deployment qualification remain separate obligations.

The candidate uses a global lock, not an implementation of a lock-free queue.
We evaluate it to isolate synchronization overhead rather than assert its
suitability for the existing runtime. Native qualification pending.
