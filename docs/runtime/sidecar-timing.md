# Sidecar timing qualification

Each loop must finish in strictly less than 1 ms. The first loop performs
100,000 pushes and the second performs 100,000 pops. The same test process
also runs DFA dispatch, information-flow checks and signing. All four tests
must pass in every trial. No warmup, sample removal or reference subtraction is
allowed. A slower host remains part of the evidence.

## Hosted comparison for issue #498

The Release Fence builds one library test executable per Cargo profile with
the locked dependencies. The test profile keeps its existing package overrides.
The release profile uses the workspace release settings and Rust's test harness.
Neither executable measures a deployed service. Four independently scheduled
Ubuntu 24.04 jobs download the same pair and verify their source revision, lock
digest and executable digests before running them.

Each job runs three trials of each profile, with one test thread per invocation.
Odd lanes run test first in rounds one and three. Even lanes use the reverse
order. A failed trial does not cancel later trials or other lanes. Each profile
also runs the bounded reference histories, ownership test, short concurrent
histories and a transfer test with four producers and two consumers. The
one-millisecond limit applies to the single-thread loops only.

## Concurrent FIFO observations

The offline Lean check regenerates 168 rows from `Runtime.BoundedFIFO.step`.
For zero, one and three usable slots, each possible initial occupancy has
24 total orders of two distinct pushes and two pops. The Rust test samples
16 schedules per occupancy. A witness must respect every completion before
a later invocation, reproduce all four replies and leave exactly the observed
drain sequence. Overlapping calls permit either order. The clock reads bracket
each call and perturb scheduling. This checks the recorded histories only.
It does not prove linearizability for all executions or verify memory ordering.

The separate `fifo_mpmc` sample records 4,000 transfers through 31 usable
slots. Wall time includes thread startup, retries, collection and joins.
Sorting and the delivery check occur after the timer. A missing or malformed
sample fails evidence collection. The elapsed value is descriptive. Keep
these observations distinct from production workload measurements.

Linux lanes also retain one `fifo_ingress_ns` sample per profile after the
timed trials. Four workers start with a 131,072-slot queue. During a requested
150 ms idle interval, `idle_wall` measures elapsed time and `idle_cpu` measures
process CPU time across threads, including any remaining worker startup.
The producer then submits 100,000 integers. The `submit` and `total` intervals
start together. The former ends after enqueueing, the latter after draining
and joining. These observations measure worker scheduling and queue overhead.
Workers drop the integers without running application handlers. Their times
do not decide the one-millisecond gate. Missing or inconsistent samples fail
evidence collection.

An ingress without live workers rejects new events and returns ownership.
The live count is a snapshot. Failure after admission remains possible.
Shutdown reports a panicked worker in builds that unwind. The workspace
release binary uses panic abort, so this recovery path applies only to
unwinding builds such as the Rust test harness.

Every lane retains host.json, results.jsonl and the raw logs. The FIFO and DFA
values are nanoseconds. The DFA sample records the wall time of the same
100,000 dispatches and the enclosing thread CPU interval. The runner rejects
duplicate or missing measurements on Linux and checks the raw wall time
against the same strict limit as the Rust test. The Linux thread CPU clock surrounds each wall measurement
and includes the wall-clock reads. Elapsed time in excess of thread time is
consistent with off-CPU delay. A pair of clocks cannot attribute delay to a
specific cause. The atomic cursor cost is a diagnostic measured after the FIFO.
Resource counters are snapshots of the enclosing cgroup, where available.

## Replay on a Linux host

From a clean checkout with Python 3.11+ and the pinned Rust toolchain, run

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
revision=$(git rev-parse HEAD)
python3 scripts/sidecar_timing.py build /tmp/sidecar-binaries --source "$revision"
python3 scripts/sidecar_timing.py run /tmp/sidecar-binaries --source "$revision" --lane 1 --report /tmp/sidecar-lane-1
```

Use a new report directory for every lane. For independent allocations,
transfer the complete trusted build directory without recompiling. Compare
the binary digests with the build logs before execution. The manifest checks
consistency and does not authenticate the publisher. The local convenience
command `bash scripts/qualify-sidecar-timing.sh /tmp/sidecar-test-1` runs the
test profile only.

Before production sign-off, identify deployment CPU models, virtualization,
CPU quotas, affinity and workload concurrency. Schedule repeated independent
allocations within each supported configuration and retain every outcome.
Hosted lanes are observational. Repeated trials within one allocation are
not independent hosts. A passing sample cannot clear historical failures
on a different host class.
