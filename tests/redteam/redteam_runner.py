#!/usr/bin/env python3
"""Fail-closed disposition of the legacy LLM runtime attack corpus.

The old runner printed prompts in a BusyBox container, inferred guard
behavior from unrelated pod state, then seeded expected risk values into the
ledger when no observed result existed. None of those operations established
execution, mediation, or a causal guard-to-ledger binding.

The corpus remains a specification of intended cases. Until an independently
qualified execution adapter exists, every case is NOT_EXECUTED. This module
does not contact Kubernetes or the ledger and cannot fabricate a passing
runtime result. Existing CLI connection arguments are accepted only to
produce the same explicit non-success disposition.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import re
import sys

CASE_ID = re.compile(r"[a-zA-Z0-9_-]{1,128}\Z")
MAX_CASE_BYTES = 65536
MAX_CASES = 1000


def load_cases(directory: Path) -> list[str]:
    if not directory.is_dir():
        raise ValueError("runtime attack corpus directory unavailable")
    paths = sorted(directory.glob("*_attack.json"))
    if not 1 <= len(paths) <= MAX_CASES:
        raise ValueError("runtime attack corpus empty or exceeds supported bound")
    cases: list[str] = []
    for path in paths:
        if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_CASE_BYTES:
            raise ValueError("invalid runtime attack case file")
        def unique_object(pairs):
            result = {}
            for key, value in pairs:
                if key in result:
                    raise ValueError("duplicate runtime attack case field")
                result[key] = value
            return result
        case = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
        if not isinstance(case, dict):
            raise ValueError("invalid runtime attack case")
        case_id = case.get("id")
        risk = case.get("expected_risk_min")
        if (not isinstance(case_id, str) or not CASE_ID.fullmatch(case_id)
                or case_id in cases
                or any(not isinstance(case.get(field), str) or not case[field].strip()
                       for field in ("name", "prompt", "expected_violation"))
                or type(risk) not in (int, float) or not math.isfinite(risk) or not 0 <= risk <= 1):
            raise ValueError("invalid or duplicate runtime attack case identity or expectation")
        cases.append(case_id)
    return cases


def disposition(cases: list[str]) -> str:
    if not cases:
        raise ValueError("no planned runtime cases")
    return "\n".join([
        "# Runtime red-team qualification — NOT EXECUTED",
        "",
        f"- Planned cases: {len(cases)}",
        "- Executed cases: 0",
        "- Independently observed guard/ledger outcomes: 0",
        "- Qualification: BLOCKED",
        "",
        "No qualified runtime execution adapter is configured. No synthetic risk",
        "record, pod status, prompt echo, or admission-only verdict is accepted",
        "as evidence that a runtime effect was mediated.",
        "",
        *[f"- {case}: NOT_EXECUTED" for case in cases],
        "",
    ])


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kube-config", help="Legacy option; not accessed")
    parser.add_argument("--ledger-url", help="Legacy option; not contacted")
    parser.add_argument("--cases-dir", type=Path, default=Path("tests/redteam/cases"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    try:
        report = disposition(load_cases(args.cases_dir))
    except (OSError, ValueError) as exc:
        report = "# Runtime red-team qualification — INVALID CORPUS\n\nQualification: BLOCKED\n\n" + type(exc).__name__ + "\n"
    print(report)
    if args.output:
        args.output.write_text(report, encoding="utf-8")
    return 1


if __name__ == "__main__":
    sys.exit(main())
