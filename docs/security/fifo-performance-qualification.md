# FIFO performance and bounded history candidate

The direct Reqwest qualification at run 46232743034 failed the existing
release gate (100k pushes 1.714518 ms, 100k pops 1.42181 ms; each threshold
is strictly below 1 ms). The paired diagnostic at run 46235875965
independently evaluated the existing mutex FIFO and a Crossbeam adapter.
The fresh-allocation medians were 578014/555392 ns for the mutex FIFO
and 423184/508623 ns for the adapter (push/pop, 31 paired rounds). These
measurements are runner-specific, not a worst-case latency guarantee.

This isolated candidate replaces the mutex FIFO with the already pinned
crossbeam-queue 0.3.12 ArrayQueue. Preserve the public capacity rounding,
reserved slot, FIFO ownership and rejection behavior; no Cargo lock
changes or threshold changes. Size observations sample the queue, not a
reservation. The native tests retain the 6144 sequential traces and
4000 concurrent deliveries. The new checker searches all legal
linearizations of each of 128 completed nine-operation histories,
including push, pop, len, is_empty and is_full, preserving real-time order.
A negative synthetic history validates the checker's rejection behavior.

The same five original release benchmarks run on two runner images.
Both retain raw diagnostics even on failure. Finite histories are not
an unbounded proof of linearizability, progress, or performance. Allocation
layout and memory overhead change with the queue backend; do not infer
identical memory consumption. This candidate must qualify before replacing
the existing implementation.

## Follow-up: short-section mutex experiment

The Crossbeam revision 2660ff90e3abab62d4a5818c9134ade0c009f069 passed
the original threshold on ubuntu-latest and failed on ubuntu-24.04
(run 46257898681, 1.126338 ms push / 1.017552 ms pop). Reconstructed
31-round fresh medians for that runner: Crossbeam 1.031130 / 1.014396 ms,
std mutex 1.350269 / 1.306107 ms, parking_lot 1.407553 / 1.381729 ms.
All eight Crossbeam factorial median pairs on that runner exceeded 1 ms
for both operations. Value width, reference opacity and allocation wrapper
did not explain the failure within these tested configurations.

This follow-up is a separate unqualified implementation on the same draft.
It isolates a private atomic acquire/release mutex behind the already locked
parking_lot 0.12.5 re-export of lock_api 0.4.14. Data access and unwinding
use lock_api's safe RAII guard. The successful CAS is the exclusive
acquisition; a Release store publishes the critical section. No relaxation
of FIFO semantics, reserved slot, ownership, test workload or release
threshold. The deque is allocated at construction and accepted pushes
do not allocate. No new dependencies or lockfile edits.

The wait path spins, yields and then sleeps, and is deliberately unfair.
This is neither lock-free nor starvation-free. It changes contention and
scheduler behavior; single-thread timing alone cannot justify deployment.
The additional test checks try-lock refusal, unwind release, publication
and 16,000 contended critical sections. The exact prior Crossbeam backend
is retained as an independent same-binary factorial control (360 timing
pairs per runner). Finite tests and the documented unsafe trait argument
are not a machine-checked Rust memory-model proof. Before integration,
require the unchanged release gate on both images, existing FIFO histories,
contention characterization and independent review of the raw mutex.

The follow-up qualification also runs 36 complete contended workload
measurements per runner: candidate and exact Crossbeam capacity control,
1/1, 4/1 and 4/4 producers/consumers, six rotated rounds. Every delivered
value is independently checked for exactly-once delivery. Record elapsed
time, per-consumer minimum/maximum delivery counts and retries. These
diagnostics include the common completion counter and scheduler overhead;
they are not uncontended timing samples or a fairness guarantee.

A separate Lean 4.7.0 model checks preservation of an atomic lock-word/
three-contender ownership invariant for every abstract state and action,
and arbitrary finite reachable traces. A guard-bypass mutation demonstrates
that the invariant rejects two owners. It assumes atomic acquisition and
owner-only release. It does not certify the Rust unsafe implementation,
memory ordering, lock_api integration, scheduler progress or performance.
The dedicated qualification job must compile the model with no sorryAx;
its execution result is pending.

## Observed qualification results at 8394bfe6

Run 46267389272: both optimized release jobs passed all five original
benchmarks. The FIFO push/pop timings were 956.815/753.151 us on
ubuntu-24.04 and 673.551/604.398 us on ubuntu-latest. Both native jobs
completed the bounded histories, critical-section checks, 360 factorial
timing pairs and 36 contended workload measurements.

Contended elapsed-time medians (ms, six rounds per cell):

| Runner | Producers/consumers | Candidate | Crossbeam |
| --- | --- | ---: | ---: |
| ubuntu-24.04 | 1/1 | 0.2788425 | 0.203291 |
| ubuntu-24.04 | 4/1 | 6.3979955 | 0.709559 |
| ubuntu-24.04 | 4/4 | 5.8555365 | 2.1235315 |
| ubuntu-latest | 1/1 | 0.315493 | 0.124009 |
| ubuntu-latest | 4/1 | 1.4148165 | 0.609250 |
| ubuntu-latest | 4/4 | 1.592586 | 0.7038365 |

These same-binary comparisons exhibit a material slowdown in all six
cells. Reject the experimental mutex for integration on this evidence,
even though the single-thread benchmark passed. No retrospectively
chosen quantitative contention threshold is claimed. The existing
runtime workload and concurrency contract need characterization before
another backend change.

The abstract lock-model job 141360315694 printed axiom-free results for
both named theorems but exited nonzero because an unused induction
variable was promoted to an error. The correction replaces that binder
with an anonymous pattern; the statement, induction and proof
obligations are unchanged. A successful strict rerun is still needed.

## Safe alternative diagnostic campaign

The rejected experimental mutex remains isolated. The next matched experiment
compares it, Crossbeam, the existing parking_lot VecDeque architecture, and
a standard-library sync_channel adapter with serialized receiver access.
No new dependency or unsafe implementation is introduced. The new
alternatives first execute 10,240 sequential bounded push/pop traces
against an independent queue model including zero usable capacity, full
rejection and drain. Each runner then records 24 rotated uncontended
100,000-operation timing pairs and 72 matched contended measurements (six
rounds per backend and producer/consumer cell); the single-consumer
workloads verify each producer's FIFO subsequence before the exactly-once
multiset check. Same-binary measurements include synchronization overhead.
The channel adapter has no concurrent size/snapshot API and is not a
drop-in production replacement. No threshold changes or selection claims
are made; qualification is pending.

## Paired CPU code-generation experiment

Target: bd72e656ccf83c7186e594f89d346fad1a34317a. This diagnostic tests whether compiler target selection changes the absolute latency of the existing ArrayQueue. Compare the production x86-64-v3 flags against target-cpu=native using distinct build directories, the same locked graph, unchanged source, original optimized test and paired alternating execution on four hosted runner jobs. Emit CPU and hypervisor identity directly in logs, retain both compiler configurations, binary digests, functional results and every timing result. Native code generation is experimental and host-specific; a successful result does not authorize deploying a host-specific executable or replacing the portable profile. Baseline failures are retained, not overwritten by candidate success. CPU model and hypervisor are not independently randomized. No performance threshold changes or unsafe code.

## Exact-head machine qualification

The historical fixed-revision and paired experiments remain intact. A new
portable runner executes the original optimized test twenty times from one
clean exact checkout and an isolated locked build, independently parses the
reported push/pop durations in integer nanoseconds, rejects zero/ambiguous
execution and requires every trial strictly below the original 1 ms limit.
It retains the exact binary digest, compiler profile, source/lock/config
identities, CPU topology, affinity, cgroup observations, and all trial logs.
The hosted workflow samples two runner labels; it is explicitly diagnostic.
For deployment qualification a trusted operator must predeclare the hardware
fleet, exact production build and representative workload/contended progress
criteria, run the same harness on separately provisioned disposable machines,
and independently authenticate hardware and result provenance. Do not run
unreviewed PR code on persistent privileged or production runners. Neither
profile labels nor passing twenty trials establish a hard real-time bound.
No threshold, FIFO implementation, or earlier rejection is changed.
