# SPDX-License-Identifier: Apache-2.0
"""Compare pinned FIFO source revisions using the same release-mode harness.

Diagnostic only. This does not replace the strict original release gate.
The checkouts retain different dependency lockfiles and surrounding code, so
measured differences do not isolate the queue implementation causally.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys

LIMIT_NS = 1_000_000
ROUNDS = 12
EXAMPLE = r"""use sidecar_watcher::concurrency::LockFreeRingBuffer;
use std::hint::black_box;
use std::time::Instant;

fn main() {
    let queue = LockFreeRingBuffer::<usize>::new(100_000);
    let start = Instant::now();
    for item in 0..100_000usize {
        assert!(black_box(&queue).push(black_box(item)).is_ok());
    }
    let push = start.elapsed().as_nanos();
    let start = Instant::now();
    for expected in 0..100_000usize {
        assert_eq!(black_box(&queue).pop(), Some(expected));
    }
    let pop = start.elapsed().as_nanos();
    assert_eq!(queue.pop(), None);
    println!("push_ns={push}");
    println!("pop_ns={pop}");
}
"""


def run(args, *, cwd=None, env=None):
    return subprocess.run(
        args, cwd=cwd, env=env, capture_output=True, text=True, check=False
    )


def required(command, *, cwd=None, env=None):
    result = run(command, cwd=cwd, env=env)
    if result.returncode:
        raise RuntimeError(
            f"{command[0]} exited {result.returncode}: "
            + (result.stderr + result.stdout)[-4000:]
        )
    return result.stdout.strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("baseline", "mutex", "crossbeam"):
        parser.add_argument("--" + key, type=Path, required=True)
        parser.add_argument("--" + key + "-sha", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    roots = {k: getattr(args, k).resolve() for k in
             ("baseline", "mutex", "crossbeam")}
    records = []
    report = {"contract": "fifo-matched-revision-diagnostic-v1",
              "original_limit_ns": LIMIT_NS, "rounds": ROUNDS,
              "source": {}, "samples": records,
              "production_qualification": False,
              "causal_implementation_effect_established": False}
    try:
        toolchain_hashes = set()
        release_profile_hashes = set()
        binaries = {}
        for name, root in roots.items():
            sha = required(["git", "rev-parse", "HEAD"], cwd=root)
            expected = getattr(args, name + "_sha")
            if not re.fullmatch(r"[0-9a-f]{40}", expected) or sha != expected:
                raise ValueError(f"{name} source SHA mismatch")
            toolchain_hashes.add(digest(root / "rust-toolchain.toml"))
            release_profile_hashes.add(digest(root / "Cargo.toml"))
            lock = root / "Cargo.lock"
            lock_before = digest(lock)
            source_file = root / "runtime/sidecar-watcher/src/concurrency.rs"
            source_before = digest(source_file)
            example = root / "runtime/sidecar-watcher/examples/fifo_branch_compare.rs"
            if example.exists():
                raise ValueError(f"refusing to overwrite {example}")
            # Historical baseline checkouts do not necessarily contain an
            # examples/ directory. Create it before adding the isolated harness.
            example.parent.mkdir(parents=True, exist_ok=True)
            example.write_text(EXAMPLE, encoding="utf-8")
            target = output / "target" / name
            env = dict(os.environ, CARGO_TARGET_DIR=str(target),
                       CARGO_INCREMENTAL="0")
            built = run(["cargo", "build", "--locked", "--release",
                         "-p", "sidecar-watcher", "--example",
                         "fifo_branch_compare"], cwd=root, env=env)
            (output / f"build-{name}.log").write_text(
                built.stdout + built.stderr, encoding="utf-8"
            )
            if built.returncode:
                raise RuntimeError(f"{name} locked release build failed")
            if digest(lock) != lock_before or digest(source_file) != source_before:
                raise RuntimeError(f"{name} tracked benchmark inputs changed")
            binary = target / "release/examples/fifo_branch_compare"
            if not binary.is_file():
                raise RuntimeError(f"{name} benchmark binary absent")
            binaries[name] = binary
            report["source"][name] = {
                "commit": sha, "concurrency_sha256": source_before,
                "cargo_lock_sha256": lock_before,
                "example_sha256": hashlib.sha256(EXAMPLE.encode()).hexdigest()
            }
        if len(toolchain_hashes) != 1 or len(release_profile_hashes) != 1:
            raise RuntimeError("toolchain or release profile differs")
        report["toolchain_sha256"] = next(iter(toolchain_hashes))
        report["cargo_profile_sha256"] = next(iter(release_profile_hashes))
        report["compiler_versions"] = {
            name: {
                "rustc": required(["rustc", "--version", "--verbose"], cwd=root),
                "cargo": required(["cargo", "--version"], cwd=root),
            }
            for name, root in roots.items()
        }
        if len({v["rustc"] for v in report["compiler_versions"].values()}) != 1:
            raise RuntimeError("Rust compiler versions differ")
        report["host"] = required(["uname", "-a"])
        report["lscpu"] = required(["lscpu"])
        if hasattr(os, "sched_getaffinity"):
            cpus = sorted(os.sched_getaffinity(0))
            report["allowed_cpus"] = cpus
            if cpus:
                try:
                    os.sched_setaffinity(0, {cpus[0]})
                    report["pinned_cpu"] = cpus[0]
                except OSError as error:
                    report["affinity_error"] = str(error)

        def sample(name, round_id, order_index, warmup=False):
            process = run([str(binaries[name])])
            raw = process.stdout
            match = re.fullmatch(r"push_ns=([0-9]+)\npop_ns=([0-9]+)\n?", raw)
            if process.returncode or not match:
                raise RuntimeError(
                    f"{name} invalid benchmark result: {process.returncode}: "
                    + (raw + process.stderr)[-4000:]
                )
            push, pop = map(int, match.groups())
            if not 0 < push < 60_000_000_000 or not 0 < pop < 60_000_000_000:
                raise ValueError("invalid duration")
            records.append({
                "round": round_id, "position": order_index,
                "variant": name, "warmup": warmup,
                "push_ns": push, "pop_ns": pop,
                "original_gate_pass": push < LIMIT_NS and pop < LIMIT_NS
            })

        # Retain warmups but exclude them from the predeclared median.
        for name in roots:
            sample(name, -1, 0, warmup=True)
        orders = [
            ("baseline", "mutex", "crossbeam"),
            ("crossbeam", "mutex", "baseline"),
            ("mutex", "crossbeam", "baseline"),
            ("baseline", "crossbeam", "mutex"),
            ("crossbeam", "baseline", "mutex"),
            ("mutex", "baseline", "crossbeam"),
        ]
        for index in range(ROUNDS):
            for position, name in enumerate(orders[index % len(orders)]):
                sample(name, index, position)
        report["summary"] = {}
        for name in roots:
            points = [r for r in records if r["variant"] == name
                      and not r["warmup"]]
            if len(points) != ROUNDS:
                raise RuntimeError(f"incomplete {name} population")
            report["summary"][name] = {
                "trials": len(points),
                "median_push_ns": statistics.median(r["push_ns"] for r in points),
                "median_pop_ns": statistics.median(r["pop_ns"] for r in points),
                "original_gate_passes": sum(r["original_gate_pass"] for r in points),
            }
        report["complete"] = True
    except Exception as error:
        report["complete"] = False
        report["error"] = f"{type(error).__name__}: {error}"
    finally:
        (output / "report.json").write_text(
            json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8"
        )
        with (output / "trials.csv").open("w", newline="", encoding="utf-8") as fp:
            writer = csv.DictWriter(
                fp, fieldnames=["round", "position", "variant", "warmup",
                                "push_ns", "pop_ns", "original_gate_pass"]
            )
            writer.writeheader()
            writer.writerows(records)
    if not report["complete"]:
        print(report.get("error"), file=sys.stderr)
        return 1
    print(json.dumps(report["summary"], sort_keys=True, indent=2))
    print("Diagnostic only; original release gate unchanged")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
