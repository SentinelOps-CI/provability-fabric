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
suitability for the existing runtime. Native qualification on the original experimental revision rejected the candidate.

## Native evidence — 2026-12-01

Source: `fa278827fd2a5465c9c1514ee1d20cfa12668a35`, [run 46683020617](https://github.com/SentinelOps-CI/provability-fabric/actions/runs/46683020617).
Each of three runners emitted all 124 paired timing rows (372 total); the
correctness workload precedes the timing loop. Fresh results, requiring both
push and pop strictly below 1 ms for each 100,000-operation trial:

| Host | Existing FIFO | Serialized candidate |
| --- | ---: | ---: |
| AMD EPYC 7763, runner 1 | 31/31 | 31/31 |
| Intel Xeon 6975P-C | 0/31 | 30/31 |
| AMD EPYC 7763, runner 3 | 31/31 | 31/31 |
| Total | 62/93 | 92/93 |

The worst fresh candidate sample on the Intel host was 1.063144 ms.
All 31 warm candidate samples on that host met the threshold. Neither
implementation meets the all-fresh-trials criterion across these hosts.
The host association is descriptive, not a controlled CPU causal estimate.
The serialized candidate is rejected; no threshold change or production
substitution is justified. Representative deployment hardware, contention
and progress requirements, and independent unsafe-boundary review remain
mandatory. A subsequent harness-only change prints diagnostics on failure
and exits nonzero explicitly instead of aborting on the timing rejection;
the workload and acceptance predicate are unchanged.
