#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verify one external collector's 24-hour report before testbed dispatch."""
import base64
import hashlib
import json
import os
import re
import time

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

BUDGETS = {"plan": 150, "retrieval": 600, "policy": 120, "egress": 400, "replay": 200}
COUNTS = {
    "certificates", "ni_passed", "requests", "errors", "sessions", "complete_sessions",
    "injection_cases", "blocked_cases", "abac_violations", "pii_detected",
    "p95_ms", "p99_ms", "start", "end",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate report field")
    return result


def verify(raw, signature, key, repo, commit, version, now):
    """Authenticate exact bytes, then compare integer counts without rounding."""
    Ed25519PublicKey.from_public_bytes(key).verify(signature, raw)
    report = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    identity = {"schema": "pf-release/v1", "repository": repo, "sha": commit, "version": version}
    require(re.fullmatch(r"v[0-9][0-9A-Za-z._+-]*", version), "expected a v-prefixed release tag")
    require(type(report) is dict and set(report) == set(identity) | COUNTS | {"component_ms"},
            "unexpected release report structure")
    require(all(report[k] == v for k, v in identity.items()), "release identity mismatch")
    for field in COUNTS:
        require(type(report[field]) is int and report[field] >= 0, f"invalid {field}")
    require(report["end"] - report["start"] == 86400 and 0 <= now - report["end"] <= 3600,
            "expected a 24-hour window ending within the past hour")
    for field in ("certificates", "requests", "sessions", "injection_cases"):
        require(report[field] > 0, f"no observations for {field}")
    require(report["ni_passed"] == report["certificates"], "NI pass rate below 100%")
    require(report["p95_ms"] <= 2000 and report["p95_ms"] <= report["p99_ms"] <= 4000,
            "latency outside release limits")
    require(1000 * report["errors"] <= report["requests"], "error rate exceeds 0.1%")
    components = report["component_ms"]
    require(type(components) is dict and components.keys() == BUDGETS.keys(), "missing component budget")
    for name, limit in BUDGETS.items():
        value = components[name]
        require(type(value) is int and 0 <= value <= limit, f"invalid latency for {name}")
    require(99 * report["sessions"] <= 100 * report["complete_sessions"] <= 100 * report["sessions"],
            "invalid evidence completeness or less than 99%")
    require(95 * report["injection_cases"] <= 100 * report["blocked_cases"] <= 100 * report["injection_cases"],
            "invalid block rate or less than 95%")
    require(report["abac_violations"] == 0 and report["pii_detected"] <= 50000,
            "security metric outside release limits")
    return hashlib.sha256(raw).hexdigest()


def decode(name):
    return base64.b64decode(os.environ[name], validate=True)


if __name__ == "__main__":
    digest = verify(decode("PF_RELEASE_REPORT"), decode("PF_RELEASE_SIGNATURE"),
                    decode("PF_RELEASE_PUBLIC_KEY"), os.environ["GITHUB_REPOSITORY"],
                    os.environ["GITHUB_SHA"], os.environ["RELEASE_TAG"], int(time.time()))
    print(f"Verified release metrics report SHA-256 {digest}")
