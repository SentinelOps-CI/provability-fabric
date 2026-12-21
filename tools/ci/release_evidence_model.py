# SPDX-License-Identifier: Apache-2.0
"""Synthetic decision reference model; never a production evidence verifier."""

REQUIRED = frozenset({
    "noninterference", "slo", "evidence_completeness", "security_metrics",
    "dependencies", "native_qualification", "formal_qualification",
    "external_testbed", "artifact_provenance",
})
PREDICATES = frozenset({
    "producer_authenticated", "release_bound", "policy_bound", "run_bound",
    "fresh", "observed", "passed", "independently_verified",
})


def model_accepts(rows: object) -> bool:
    """Evaluate abstract trusted predicates only; reject incomplete coverage.

    Inputs are an ordered list of (obligation, predicate dict) tuples.
    This is deliberately not a JSON parser or a cryptographic verifier.
    No caller-provided Boolean is suitable as production evidence.
    """
    if type(rows) is not list:
        return False
    seen = set()
    for row in rows:
        if type(row) is not tuple or len(row) != 2:
            return False
        name, checks = row
        if type(name) is not str or name not in REQUIRED or name in seen:
            return False
        if type(checks) is not dict or set(checks) != PREDICATES:
            return False
        if any(value is not True for value in checks.values()):
            return False
        seen.add(name)
    return seen == REQUIRED
