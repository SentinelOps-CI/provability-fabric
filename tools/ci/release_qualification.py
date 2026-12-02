# SPDX-License-Identifier: Apache-2.0
"""Independent semantic checks for retained qualification observations.

This module consumes exact bytes from a separately authenticated collector.
It does not authenticate a scan database, certify a runner, or authorize a
release. Scope and expected populations must be provisioned independently.
"""
from dataclasses import dataclass
import hashlib
import json
import re

from tools.ci.github_run_evidence import EvidenceError, _check, _json_object

MAX = 16 * 1024 * 1024
SEVERITIES = ("info", "low", "moderate", "high", "critical")
NPM_CASES = {
    "ledger-standalone-all": ("runtime/ledger/package-lock.json", ()),
    "ledger-standalone-production": ("runtime/ledger/package-lock.json", ("high","critical")),
    "ledger-workspace-all": ("package-lock.json", ()),
    "ledger-workspace-production": ("package-lock.json", ("high","critical")),
    "sdk-standalone-all": ("core/sdk/typescript/package-lock.json", SEVERITIES),
    "sdk-standalone-production": ("core/sdk/typescript/package-lock.json", SEVERITIES),
    "demo-standalone-all": ("demos/verifiable-mcp-fraud/package-lock.json", SEVERITIES[2:]),
    "demo-standalone-production": ("demos/verifiable-mcp-fraud/package-lock.json", SEVERITIES[2:]),
}
HASH = re.compile(r"[0-9a-f]{64}\Z")
TEST = re.compile(r"[A-Za-z0-9_:.-]{1,512}\Z")
DECL = re.compile(r"[A-Za-z_][A-Za-z0-9_.']{0,511}\Z")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def parse(raw):
    _check(type(raw) is bytes and 0 < len(raw) <= MAX, "invalid evidence bytes")
    try:
        obj = json.loads(raw.decode("utf-8"), object_pairs_hook=_json_object,
                         parse_constant=lambda _: (_ for _ in ()).throw(ValueError("nonfinite")))
    except (UnicodeError, ValueError, RecursionError):
        raise EvidenceError("invalid evidence JSON") from None
    _check(type(obj) is dict, "expected evidence object")
    return obj


def natural(n):
    return type(n) is int and 0 <= n <= 2**53 - 1


def npm_report(raw, lock_bytes, forbidden, exit_code):
    """Recompute npm audit v2 severity counts and validate locked node paths."""
    report, lock = parse(raw), parse(lock_bytes)
    _check(type(exit_code) is int and exit_code in (0,1), "invalid npm exit")
    _check(report.get("auditReportVersion") == 2 and type(report["auditReportVersion"]) is int
           and "error" not in report and type(report.get("vulnerabilities")) is dict
           and lock.get("lockfileVersion") == 3 and type(lock.get("packages")) is dict
           and "" in lock["packages"], "unsupported npm evidence format")
    meta = report.get("metadata")
    _check(type(meta) is dict and type(meta.get("dependencies")) is dict
           and natural(meta["dependencies"].get("total")) and meta["dependencies"]["total"] > 0,
           "empty or invalid audit population")
    counts = meta.get("vulnerabilities")
    _check(type(counts) is dict and set(counts) == set(SEVERITIES) | {"total"}
           and all(natural(v) for v in counts.values()), "invalid severity totals")
    actual = dict.fromkeys(SEVERITIES, 0)
    for name, finding in report["vulnerabilities"].items():
        _check(type(finding) is dict and finding.get("name") == name
               and type(finding.get("severity")) is str and finding["severity"] in actual,
               "invalid finding")
        nodes = finding.get("nodes")
        _check(type(nodes) is list and bool(nodes)
               and all(type(n) is str and n in lock["packages"] and n for n in nodes)
               and len(set(nodes)) == len(nodes), "finding absent from locked graph")
        actual[finding["severity"]] += 1
    _check(counts == (actual | {"total":sum(actual.values())}), "severity count mismatch")
    _check(counts["total"] != 0 or exit_code == 0, "clean report with failed process")
    _check(not any(counts[s] for s in forbidden), "dependency severity threshold failed")
    # The ledger all-scopes reports are retained diagnostics, not an extra gate.
    # SDK requires exit zero; demo uses audit-level=moderate; ledger production
    # permits lower severity reports and their default nonzero npm exit.
    if tuple(forbidden) in (SEVERITIES, SEVERITIES[2:]):
        _check(exit_code == 0, "required npm audit failed")
    return counts


def adjudicate_npm(locks, expected_locks, reports):
    """Eight actual scan results, four independently pinned lockfiles."""
    paths = {path for path, _ in NPM_CASES.values()}
    _check(type(locks) is dict and type(expected_locks) is dict
           and set(locks) == set(expected_locks) == paths, "incomplete npm lock inventory")
    for path in paths:
        raw, pin = locks[path], expected_locks[path]
        _check(type(raw) is bytes and 0 < len(raw) <= MAX and type(pin) is str
               and HASH.fullmatch(pin) and digest(raw) == pin, "npm lock identity mismatch")
    _check(type(reports) is dict and set(reports) == set(NPM_CASES), "incomplete npm scan inventory")
    results = {}
    for case, (path, forbidden) in NPM_CASES.items():
        row = reports[case]
        _check(type(row) is tuple and len(row) == 2, "invalid npm scan row")
        raw, status = row
        results[case] = {"counts": npm_report(raw, locks[path], forbidden, status),
                         "report_sha256": digest(raw), "lock_sha256": expected_locks[path]}
    return results


def _log(raw):
    _check(type(raw) is bytes and 0 < len(raw) <= MAX, "invalid native log size")
    try:
        return raw.decode("utf-8", errors="strict")
    except UnicodeError:
        raise EvidenceError("invalid native log encoding") from None


def adjudicate_libtest(raw, expected_tests, exit_code):
    """One nonparallel Rust libtest invocation; exact successful test population.

    No ignored or filtered tests may substitute for a mandatory case. A
    separately planned invocation may intentionally filter unrelated tests.
    """
    _check(type(expected_tests) is tuple and 0 < len(expected_tests) <= 100000
           and all(type(n) is str and TEST.fullmatch(n) for n in expected_tests)
           and len(set(expected_tests)) == len(expected_tests), "invalid native test plan")
    _check(type(exit_code) is int and exit_code == 0, "native test process failed")
    lines = _log(raw).splitlines()
    starts = [re.fullmatch(r"running (\d+) tests?", s) for s in lines if s.startswith("running ")]
    _check(len(starts) == 1 and starts[0] and int(starts[0][1]) == len(expected_tests),
           "native execution population mismatch")
    rows = [re.fullmatch(r"test ([A-Za-z0-9_:.-]+) \.\.\. ok", s)
            for s in lines if s.startswith("test ") and not s.startswith("test result:")]
    _check(all(rows) and len(rows) == len(expected_tests)
           and {m[1] for m in rows} == set(expected_tests), "native case failure or omission")
    summaries = [s for s in lines if s.startswith("test result:")]
    _check(len(summaries) == 1 and re.fullmatch(
        rf"test result: ok\. {len(expected_tests)} passed; 0 failed; 0 ignored; 0 measured; \d+ filtered out; finished in \d+(?:\.\d+)?s",
        summaries[0]), "native test summary mismatch")
    return {"test_count":len(rows),"log_sha256":digest(raw)}


def adjudicate_lean_axioms(raw, expected, exit_code):
    """Strict stdout from a dedicated Lean -DwarningAsError=true invocation.

    Each exact declaration has its own allowed axiom inventory, provisioned
    independently. This is not a proof of theorem relevance or refinement.
    """
    _check(type(expected) is dict and 0 < len(expected) <= 10000
           and all(type(name) is str and DECL.fullmatch(name) and type(axioms) is tuple
                   and len(set(axioms)) == len(axioms)
                   and all(type(a) is str and DECL.fullmatch(a) and a != "sorryAx" for a in axioms)
                   for name, axioms in expected.items()), "invalid formal plan")
    _check(type(exit_code) is int and exit_code == 0, "Lean process failed")
    seen = {}
    for line in _log(raw).splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        _check(match and match[1] in expected and match[1] not in seen, "unexpected Lean output")
        axioms = tuple(match[2].split(", ")) if match[2] else ()
        _check(len(set(axioms)) == len(axioms) and "sorryAx" not in axioms
               and set(axioms) == set(expected[match[1]]), "axiom inventory mismatch")
        seen[match[1]] = axioms
    _check(set(seen) == set(expected), "missing formal declarations")
    return {"declaration_count":len(seen),"log_sha256":digest(raw)}
