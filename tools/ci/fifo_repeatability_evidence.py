# SPDX-License-Identifier: Apache-2.0
"""Adjudicate the original FIFO repeatability evidence, not hardware suitability.

The five gate trials and 310 paired diagnostic rows are distinct populations.
A complete report may contain failed gates; no failed trial is discarded.
The caller pins source/run identities. Host metadata remains runner-reported.
"""
import argparse
import csv
from decimal import Decimal
import hashlib
import io
import json
from pathlib import Path
import re
from statistics import median

MAX_BYTES = 4 * 1024 * 1024
LIMIT_NS = 1_000_000
TRIALS = tuple(range(1, 6))
IMPLEMENTATIONS = ("production", "std_mutex", "parking_lot_reference",
                   "sequential_control", "crossbeam_arrayqueue")
STATES = ("fresh", "warm")
ROUNDS = tuple(range(31))
DURATION = re.compile(r"(\d{1,12}(?:\.\d{1,9})?)(ns|µs|ms|s)\Z")
UNITS = {"ns": 1, "µs": 1000, "ms": 1_000_000, "s": 1_000_000_000}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(directory, name):
    with (directory / name).open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    require(0 < len(raw) <= MAX_BYTES, "invalid evidence size: " + name)
    return raw


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def text(raw):
    return raw.decode("utf-8", errors="strict")


def nanoseconds(value):
    match = DURATION.fullmatch(value)
    require(match is not None, "invalid Rust duration")
    result = Decimal(match[1]) * UNITS[match[2]]
    require(0 < result <= 60_000_000_000 and result == result.to_integral_value(),
            "invalid duration magnitude or precision")
    return int(result)


def adjudicate_trial(raw, claimed):
    lines = text(raw).splitlines()
    require(lines.count("running 1 test") == 1, "invalid gate population")
    push = [re.fullmatch(r"test concurrency::tests::test_performance_benchmark \.\.\. 100k push operations: (.+)", line)
            for line in lines if "100k push operations:" in line]
    pop = [re.fullmatch(r"100k pop operations: (.+)", line)
           for line in lines if "100k pop operations:" in line]
    require(len(push) == len(pop) == 1 and push[0] and pop[0], "missing or duplicate gate measurements")
    push_ns, pop_ns = nanoseconds(push[0][1]), nanoseconds(pop[0][1])
    passed = push_ns < LIMIT_NS and pop_ns < LIMIT_NS
    expected = "pass" if passed else "fail"
    require(claimed == expected, "recorded gate verdict contradicts duration")
    summaries = [line for line in lines if line.startswith("test result:")]
    summary = (r"test result: ok\. 1 passed; 0 failed" if passed
               else r"test result: FAILED\. 0 passed; 1 failed")
    require(len(summaries) == 1 and re.fullmatch(
        summary + r"; 0 ignored; 0 measured; \d+ filtered out; finished in \d+(?:\.\d+)?s",
        summaries[0]), "gate test result mismatch")
    return {"push_ns": push_ns, "pop_ns": pop_ns, "outcome": expected,
            "log_sha256": sha(raw)}


def paired(raw):
    rows = list(csv.reader(io.StringIO(text(raw)), strict=True))
    require(bool(rows) and rows[0] == ["implementation", "allocation_state", "round", "push_ns", "pop_ns"],
            "invalid paired diagnostic header")
    expected = {(name, state, str(round_id)) for name in IMPLEMENTATIONS
                for state in STATES for round_id in ROUNDS}
    values = {}
    for row in rows[1:]:
        require(len(row) == 5, "invalid diagnostic row")
        key = tuple(row[:3])
        require(key in expected and key not in values, "unexpected or repeated diagnostic cell")
        require(all(re.fullmatch(r"[1-9][0-9]{0,10}", value) and int(value) <= 60_000_000_000
                    for value in row[3:]), "invalid diagnostic duration")
        values[key] = tuple(map(int, row[3:]))
    require(set(values) == expected, "incomplete diagnostic population")
    result = []
    for name in IMPLEMENTATIONS:
        for state in STATES:
            samples = [values[name, state, str(i)] for i in ROUNDS]
            result.append({"implementation": name, "allocation_state": state, "count": len(samples),
                           "median_push_ns": median(row[0] for row in samples),
                           "median_pop_ns": median(row[1] for row in samples)})
    return {"row_count": len(values), "sha256": sha(raw), "cells": result}


def adjudicate(directory, *, source, tree, run, attempt, replica):
    require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (source, tree))
            and all(re.fullmatch(r"[1-9][0-9]*", x) for x in (run, attempt))
            and replica in ("1", "2", "3"), "invalid expected identity")
    environment = read(directory, "environment.txt")
    lines = text(environment).splitlines()
    require(len(lines) >= 5 and lines[:2] == [source, tree]
            and lines[4] == f"run={run} attempt={attempt} replica={replica}", "runner identity mismatch")
    outcomes = read(directory, "outcomes.csv")
    rows = list(csv.reader(io.StringIO(text(outcomes)), strict=True))
    require(len(rows) == len(TRIALS) and all(len(row) == 2 and row[0] == str(i)
            and row[1] in ("pass", "fail") for row, i in zip(rows, TRIALS)),
            "incomplete or invalid gate trial inventory")
    trials = [{"trial": i, **adjudicate_trial(read(directory, f"trial-{i}.txt"), row[1])}
              for row, i in zip(rows, TRIALS)]
    diagnostics = paired(read(directory, "paired.csv"))
    return {"contract": "pf-fifo-repeatability-observation-v1", "source": source,
            "tree": tree, "run": run, "attempt": attempt, "replica": replica,
            "environment_sha256": sha(environment), "outcomes_sha256": sha(outcomes),
            "original_limit_ns": LIMIT_NS, "trials": trials, "diagnostics": diagnostics,
            "all_original_gates_passed": all(row["outcome"] == "pass" for row in trials),
            "representative_hardware_established": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    for name in ("source", "tree", "run", "attempt", "replica"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    report = adjudicate(args.directory, source=args.source, tree=args.tree,
                        run=args.run, attempt=args.attempt, replica=args.replica)
    print(json.dumps(report, sort_keys=True, indent=2))
    return 0 if report["all_original_gates_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
