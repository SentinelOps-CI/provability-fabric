# Release evidence contract: interim containment

Tracking: #485. The historical Release Fence evaluated fixed simulated
NI, SLO, evidence-completeness and security metrics. It also reported
external testbed completion without consuming an actual result. The
historical implementation is retained in Git.

The replacement is deliberately a containment mechanism, not an implemented
production release gate. Tag events and non-dry-run dispatches fail. A
manual dry run or PR exercises rejection tests only. No deployment,
publication or cross-repository dispatch occurs. A failed report write
also blocks the workflow. Runner identity fields are diagnostic metadata,
not independently authenticated provenance.

A green containment test means the rejection executable passed its tests.
It supplies no production approval, runtime security measurement, or
release evidence. The workflow does not prevent tag creation or manual
GitHub Release publication: separate administrative controls are required.

## Required subsequent implementation

The trusted release policy must identify mandatory obligations independently
of the candidate-supplied report. For each obligation, require authenticated
producer identity, exact source revision, release reference, artifact digest
and policy revision, run identity, freshness, an observed result and an
independently verified outcome. Reject missing or duplicate obligations,
invalid signatures, mismatches, untrusted producers, simulation records and
failed checks. Preserve the original numerical thresholds. Require actual
NI, SLO, evidence-completeness and security metrics, external testbed
results, native/formal qualification and fresh dependency scans.

Define the threat model, key lifecycle, trusted runner and verifier
boundary, release approval semantics and protected publication controls.
Formalize the abstract decision contract and independently test the
implementation against it. Do not introduce a positive approval path until
these obligations have been implemented and qualified.

## Abstract decision model (separate from production containment)

`Runtime/ReleaseEvidence.lean` specifies a fixed nine-obligation policy
and eight independently established Boolean predicates for each obligation.
It proves soundness and completeness of conjunction relative to those
abstract predicates and exact coverage. Coverage is a trusted input to
the Lean model, not a proof of parser correctness. The separate Python
reference model derives exact coverage from its rows, rejects unknown,
missing and duplicate obligations, malformed field sets and non-Boolean
values, and exhaustively tests the Boolean obligation and per-row domains.
The two implementations share a documented policy; no refinement theorem
for Python parsing or cryptographic verification is claimed.

The predicates represent results of future trusted verifiers:
authenticated producer; source/release/artifact binding; policy binding;
run identity binding; freshness; observed (non-simulated) result; pass
under the original metric threshold; and independent verification. The
model does not authenticate claims, calculate metrics, retrieve artifacts
or check external services. Its positive verdict is a synthetic contract
result only. It is not called by the production containment executable.
There is no publication or deployment path. Full #485 remains open.
