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
