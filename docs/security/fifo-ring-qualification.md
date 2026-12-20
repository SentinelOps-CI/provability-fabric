# Bounded FIFO qualification

The single release check failed for [960d82b6](https://github.com/SentinelOps-CI/provability-fabric/actions/runs/50641815330/job/156263476710)
and [76ff6958](https://github.com/SentinelOps-CI/provability-fabric/actions/runs/50641603058/job/156262815311).
The [paired trials](https://github.com/SentinelOps-CI/provability-fabric/actions/runs/50641602922/job/156262814329)
also show hardware sensitivity. Crossbeam is the comparison baseline.

## Candidate and limitations

Keep the public name for existing clients. One acquire transition serializes
access to the initialized ring. Release publishes the entire operation.
Initialization costs O(rounded capacity) and touches the slot tags. Each
successful operation moves one value. A rejected push returns its argument.
A slot is occupied exactly on the circular interval from head inclusive to
tail exclusive. A push fills the vacant tail unless advancing it would
reach head. A pop takes the head unless the indices agree. Both indices
stay masked. With one slot the ring is both empty and full.

The implementation trades parallelism for lower uncontended coordination
cost. A preempted owner blocks progress and a waiter might starve. Review
the unsafe boundary, memory footprint and representative contention costs
prior to adoption. No latency guarantee extends to arbitrary hosts.

## Evidence to retain

Run the original 100,000 pushes and 100,000 pops five times per replica.
Each phase must take strictly less than 1 ms every time. Retain all three
replicas, including misses, and compare the rotating fresh and warm
production and Crossbeam diagnostic rows. No host filtering or retries
to select successes. The isolated checks and optimized tests cover finite
histories only. The history oracle respects real-time precedence, checks
accepted and rejected values, and rejects an impossible empty-queue pop.

## Contended delivery

Run `cargo run --locked --release -p sidecar-watcher --example fifo_contention`.
Compare ten alternating pairs for each of 1/1, 4/1 and 4/4 writers/readers
with 31 and 1,023 usable slots. Each sample delivers 100,000 distinct values.
Time starts at release of the start barrier and ends at the last worker's
completion. The fixed consumer quotas expose stragglers and avoid a shared
progress counter. Full and empty attempts yield the thread. Per-reader
subsequences must respect writer order. Across readers, verify exact delivery
and final emptiness. The separate history checker tests global ordering.

A paired time ratio above one means the ring took longer. Include all samples
and inspect slow runs and retry counts. These wall times include scheduling,
backpressure and result collection. They do not measure individual operation
latency or establish fairness. The strict 1 ms checks continue to apply to
each phase of the original sequential benchmark.
