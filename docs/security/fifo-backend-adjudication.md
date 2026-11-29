# FIFO backend adjudication

## Exact evidence and selection

The consolidated parking_lot VecDeque implementation failed the original
100,000-operation release gate at 9d16f20c9340b374e347216259b82009da26e62c
(run 46274492565, job 141382567292): 1,869,735 ns push / 1,697,525 ns pop.
The same job retained all 310 paired diagnostic records. Fresh medians
(ns, 31 rounds) were 1,736,295 / 1,701,858 for production and
1,355,121 / 1,312,253 for Crossbeam. Warm medians were
1,702,437 / 1,702,627 and 1,344,327 / 1,310,540 respectively.
Crossbeam also exceeded 1 ms in those cells.

The separate same-binary experiment at
461187fb58b25dc523272faed9d2d5151df67997 (run 46274634507)
passed both runner jobs, 10,240 bounded traces for the two diagnostic
alternatives, 24 sequential pairs and 72 contended records per runner.
The following are elapsed-time medians in ns (six rounds per cell).
These are synthetic workloads, not measured production traffic.

| Runner | P/C | Experimental mutex | Crossbeam | parking_lot | sync_channel |
| --- | --- | ---: | ---: | ---: | ---: |
| ubuntu-24.04 | 1/1 | 1054190 | 238809 | 730491 | 243706 |
| ubuntu-24.04 | 4/1 | 6324004.5 | 678433.5 | 8455627.5 | 2037186 |
| ubuntu-24.04 | 4/4 | 6040677.5 | 2087783 | 3640706 | 1875590 |
| ubuntu-latest | 1/1 | 210032 | 136580.5 | 283137 | 262651 |
| ubuntu-latest | 4/1 | 1387104.5 | 487871.5 | 1478678 | 1022624.5 |
| ubuntu-latest | 4/4 | 1910264.5 | 696271.5 | 1483500.5 | 1225185.5 |

Crossbeam had lower medians than the current parking_lot implementation
in all six cells and the experimental mutex in all six. It had the
lowest observed median in five cells; the channel adapter won the
ubuntu-24.04 4/4 cell but lacks the full public queue observation API.
Crossbeam is the best supported candidate preserving the existing public
bounded FIFO contract. Import only the previously exercised backend
implementation from 2660ff90e3abab62d4a5818c9134ade0c009f069, not the
experimental branch or custom mutex. Move the already pinned
crossbeam-queue 0.3.12 from dev-only to normal dependency; the workspace
lockfile already contains the crate and edge.

The original rounded capacity and reserved slot, zero usable capacity,
rejection ownership, FIFO order, and public observation methods remain.
Size/empty/full observations do not reserve capacity for a subsequent
operation. Do not claim a new proof of Crossbeam internals, a progress
guarantee, or a deployed service performance SLO.

## Acceptance

The original strict 1 ms release gate remains unchanged. This candidate
does not resolve the absolute threshold on all runners by construction;
the archived Intel and latest failed-run diagnostic data show the
possibility of continued failure. Retain all failed runs and paired
diagnostics. Fresh exact-head qualification is required. No change to
acceptance criteria is authorized by these comparative results.
