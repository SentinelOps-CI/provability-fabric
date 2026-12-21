# SPDX-License-Identifier: Apache-2.0
"""Interim release containment; intentionally has no approval path.

The event identity is diagnostic metadata from the runner, not proof of
provenance. Future release approval requires an independently trusted
evidence verifier. This program never authorizes publishing or deploying.
"""
import argparse
import json
import os
import re
import sys
from pathlib import Path
from typing import Mapping

IDENTITY_FIELDS = {
    "repository": "GITHUB_REPOSITORY",
    "commit": "GITHUB_SHA",
    "ref": "GITHUB_REF",
    "event": "GITHUB_EVENT_NAME",
    "run_id": "GITHUB_RUN_ID",
    "run_attempt": "GITHUB_RUN_ATTEMPT",
}


def blocked_report(env: Mapping[str, str]) -> dict:
    """Record runner identity and explicit non-approval, even if incomplete."""
    identity = {key: env.get(variable, "") for key, variable in IDENTITY_FIELDS.items()}
    valid = (
        bool(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", identity["repository"]))
        and bool(re.fullmatch(r"[a-f0-9]{40}", identity["commit"]))
        and identity["ref"].startswith("refs/")
        and identity["event"] in {"push", "workflow_dispatch"}
        and all(re.fullmatch(r"[1-9][0-9]*", identity[key]) for key in ("run_id", "run_attempt"))
    )
    return {
        "schema_version": 1,
        "kind": "release_containment",
        "decision": "BLOCKED",
        "production_approved": False,
        "identity": identity,
        "identity_format_valid": valid,
        "reason": "TRUSTED_RELEASE_EVIDENCE_UNAVAILABLE" if valid else "INVALID_OR_MISSING_RUN_IDENTITY",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = blocked_report(os.environ)
    # Failure to write evidence must never become approval.
    try:
        args.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    except OSError as exc:
        print(f"Release blocked: unable to write containment report: {exc}", file=sys.stderr)
        return 1
    print(f"Release blocked: {report['reason']}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
