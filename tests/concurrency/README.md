# Sidecar FIFO memory and progress checks

The release benchmark still measures individual operations through a shared
queue. The tests here check ordering and progress assumptions separately.

## Reproduction

Run `bash scripts/verify-lean.sh` with the pinned compiler. This regenerates
the reference histories, checks their exact contents, audits the slot lemmas
and runs the proof negative controls. With Relacy revision
`8fa4178d8c1c4106cd941d17da1e26b2cc9e377b` checked out at `$RELACY`,
run from the repository root with GCC 14 or a compatible C++20 compiler.

```sh
g++ -std=c++20 -O1 -I"$RELACY" tests/concurrency/fifo_memory.cpp -o /tmp/fifo-memory
/tmp/fifo-memory --deep
```

The two-thread checks use full search. The wakeup test intentionally replaces
the publisher's read-modify-write with a load in its negative control. Expect
one assertion report for that variant, followed by `Negative control detected`.
Require a zero process exit status. The four-thread model uses a context
bound of two with `--deep` or one by default. It also runs 100,000 randomized
schedules per initial occupancy. Neither search proves all executions.

## What the model checks

Two pushes and two pops share a queue with zero, one or three usable slots.
Start the cursors just below machine-word rollover. Model each slot guard
with an acquire exchange and release store, and the payload with a tracked
non-atomic variable. Each completed history must match an order generated
from Lean, including replies, residual items and every return before a later
invocation. The scheduler records those boundaries without adding a fence
to the queue. That is a stronger observation than ordering only calls linked
by explicit synchronization. The model uses integer payloads and yields on
retry. It omits arbitrary destructors, backoff timing and OS parking.

For example, with one usable slot a producer can fill the queue, a consumer
can remove its item, and another producer can read an old head through a
different slot. The final producer must recheck the apparently full queue
under the observed front guard. Without that check the simulator found a
rejection inconsistent with the observed order. The second guard is always
a try-lock. The producer releases the tail before backing off on contention.

## Progress boundary

The historical Rust type name does not imply a lock-free implementation.
If a producer pauses while holding the tail slot before advancing the cursor,
other producers can retry forever. There is no per-caller starvation bound.
The Lean model proves conservation of outstanding guards in modification
order, the stalled-owner counterexample, and the next exchange's success
after release. The cursor lemma assumes visibility of earlier advances from
the guarded slot and a word modulus divisible by the number of slots. It
does not derive these premises from Rust or verify the compiler. The model
and Rust implementation must be reviewed together whenever either changes.
