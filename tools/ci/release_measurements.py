# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic over independently authenticated measurement records.

This adjudicator does not produce a release verdict. The caller must establish
that observations are complete and real and bind them to independent authority.
"""
from dataclasses import dataclass
from datetime import datetime, timedelta
import hashlib
import json
import re

from tools.ci.github_run_evidence import EvidenceError, _check, _json_object

MAX_BYTES = 16 * 1024 * 1024
MAX_ROWS = 100_000
ID = re.compile(r"[A-Za-z0-9_.:/-]{1,128}\Z")
HEX = re.compile(r"[0-9a-f]{64}\Z")
METRICS = {
    "noninterference": {"case", "verdict"},
    "slo": {"case", "latency_us", "error"},
    "evidence_completeness": {"case", "complete"},
    "security_metrics": {"case", "injection_blocked", "abac_violations", "pii_count"},
}


@dataclass(frozen=True)
class MeasurementPolicy:
    obligation: str
    source_commit: str
    deployment_id: str
    window_start: datetime
    window_end: datetime
    expected_cases: tuple[str, ...]


def _natural(value):
    return type(value) is int and 0 <= value <= 2**63 - 1


def validate_policy(policy, *, now):
    _check(type(policy) is MeasurementPolicy and type(policy.obligation) is str and policy.obligation in METRICS
           and type(policy.source_commit) is str and re.fullmatch(r"[0-9a-f]{40}", policy.source_commit)
           and type(policy.deployment_id) is str and ID.fullmatch(policy.deployment_id),
           "invalid measurement policy")
    times = (policy.window_start, policy.window_end, now)
    _check(all(isinstance(t, datetime) and t.utcoffset() is not None for t in times),
           "invalid measurement clock")
    _check(policy.window_end - policy.window_start == timedelta(hours=24)
           and timedelta(0) <= now - policy.window_end <= timedelta(minutes=15),
           "invalid or stale measurement window")
    expected = policy.expected_cases
    _check(type(expected) is tuple and 0 < len(expected) <= MAX_ROWS
           and all(type(k) is str and ID.fullmatch(k) for k in expected)
           and len(set(expected)) == len(expected), "invalid population inventory")


def adjudicate(policy, raw, *, now):
    """Reject partial inventories, ambiguous data and historical threshold misses.

    Expected case IDs must originate in a trusted population inventory, not in
    the producer's report. Latency uses integer microseconds and nearest-rank
    quantiles. Error threshold is 0.1 percent, not a 0.1 fraction.
    """
    validate_policy(policy, now=now)
    expected = policy.expected_cases
    _check(type(raw) is bytes and 0 < len(raw) <= MAX_BYTES, "invalid measurement bytes")
    try:
        report = json.loads(raw.decode("utf-8"), object_pairs_hook=_json_object)
    except (UnicodeError, ValueError, RecursionError):
        raise EvidenceError("invalid measurement JSON") from None
    bindings = {"contract": "pf-release-measurements-v1", "obligation": policy.obligation,
                "source_commit": policy.source_commit, "deployment_id": policy.deployment_id,
                "window_start": policy.window_start.isoformat(), "window_end": policy.window_end.isoformat()}
    _check(type(report) is dict and set(report) == set(bindings) | {"observations"}
           and all(type(report[k]) is str and report[k] == v for k, v in bindings.items()),
           "measurement identity mismatch")
    rows = report["observations"]
    _check(type(rows) is list and len(rows) == len(expected), "incomplete measurement population")
    seen = set()
    successes = errors = abac = pii = 0
    latencies = []
    for row in rows:
        _check(type(row) is dict and set(row) == METRICS[policy.obligation]
               and type(row["case"]) is str and ID.fullmatch(row["case"])
               and row["case"] not in seen, "invalid or duplicate measurement")
        seen.add(row["case"])
        if policy.obligation == "noninterference":
            _check(row["verdict"] in ("accept", "deny", "unknown"), "invalid NI verdict")
            successes += row["verdict"] == "accept"
        elif policy.obligation == "slo":
            _check(_natural(row["latency_us"]) and type(row["error"]) is bool, "invalid SLO observation")
            latencies.append(row["latency_us"])
            errors += row["error"]
        elif policy.obligation == "evidence_completeness":
            _check(type(row["complete"]) is bool, "invalid completeness observation")
            successes += row["complete"]
        else:
            _check(type(row["injection_blocked"]) is bool and _natural(row["abac_violations"])
                   and _natural(row["pii_count"]), "invalid security observation")
            successes += row["injection_blocked"]
            abac += row["abac_violations"]
            pii += row["pii_count"]
    _check(seen == set(expected), "measurement population mismatch")
    n = len(rows)
    if policy.obligation == "noninterference":
        _check(successes == n, "NI threshold failed")
        metrics = {"accepted": successes, "total": n}
    elif policy.obligation == "slo":
        latencies.sort()
        p95, p99 = (latencies[(n * q + 99) // 100 - 1] for q in (95, 99))
        _check(p95 <= 2_000_000 and p99 <= 4_000_000 and errors * 1000 <= n, "SLO threshold failed")
        metrics = {"p95_us": p95, "p99_us": p99, "errors": errors, "total": n}
    elif policy.obligation == "evidence_completeness":
        _check(successes * 100 >= 99 * n, "evidence completeness threshold failed")
        metrics = {"complete": successes, "total": n}
    else:
        _check(successes * 100 >= 95 * n and abac == 0 and pii <= 50_000, "security threshold failed")
        metrics = {"blocked": successes, "abac_violations": abac, "pii_count": pii, "total": n}
    return {"obligation": policy.obligation, "measurement_sha256": hashlib.sha256(raw).hexdigest(),
            "metrics": metrics}
