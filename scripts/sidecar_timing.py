#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build once, then qualify the same sidecar test executables on independent hosts."""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

PROFILES = ("test", "release")
TIMING = (
    "concurrency::tests::test_performance_benchmark",
    "crypto::tests::test_signing_performance_benchmark",
    "dfa::tests::test_performance_benchmark",
    "ifc_labels::tests::test_performance_benchmark",
)
BEHAVIOR = tuple("concurrency::tests::" + name for name in (
    "fifo_matches_reference_for_short_histories",
    "fifo_concurrent_histories_match_lean",
    "fifo_transfers_ownership_without_retaining_a_copy",
    "test_concurrent_ring_buffer",
))
if sys.platform == "linux":
    BEHAVIOR += ("concurrency::tests::fifo_ingress_observation",)
FIFO = re.compile(r"^fifo_ns push=([0-9]{1,20}) pop=([0-9]{1,20}) cas=([0-9]{1,20}) push_cpu=([0-9]{1,20}) pop_cpu=([0-9]{1,20}) cas_cpu=([0-9]{1,20})$", re.M)
DFA = re.compile(r"^dfa_ns wall=([0-9]{1,20}) cpu=([0-9]{1,20})$", re.M)
FIELDS = ("push", "pop", "cas", "push_cpu", "pop_cpu", "cas_cpu")
LIMIT_NS = 1_000_000


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build(directory, profile, source):
    directory.mkdir(parents=True, exist_ok=True)
    command = ["cargo", "test", "--locked", "-p", "sidecar-watcher", "--lib",
               "--no-run", "--message-format=json-render-diagnostics"]
    if profile == "release":
        command.append("--release")
    output = subprocess.check_output(command, text=True)
    artifacts = [row["executable"] for row in map(json.loads, output.splitlines())
                 if row["reason"] == "compiler-artifact" and row.get("executable")
                 and row["target"]["name"] == "sidecar_watcher" and row["profile"]["test"]]
    if len(artifacts) != 1:
        raise RuntimeError(f"expected one {profile} library test executable")
    binary = directory / profile
    shutil.copyfile(artifacts[0], binary)
    metadata = {
        "source": source, "profile": profile, "sha256": digest(binary),
        "lock": digest(Path("Cargo.lock")), "command": command,
        "rustc": subprocess.check_output(["rustc", "-Vv"], text=True),
        "cargo": subprocess.check_output(["cargo", "-V"], text=True).strip(),
    }
    (directory / f"{profile}.json").write_text(json.dumps(metadata, indent=2))
    print(json.dumps(metadata))


def snapshot():
    """Only collect CPU and resource counters. Missing kernel interfaces stay explicit."""
    result = {}
    for filename in ("cpu.max", "cpu.stat", "cpuset.cpus.effective", "memory.max"):
        try:
            result[filename] = (Path("/sys/fs/cgroup") / filename).read_text().strip()
        except OSError:
            result[filename] = None
    if hasattr(os, "sched_getaffinity"):
        result["affinity"] = sorted(os.sched_getaffinity(0))
    return result


def assess(output, exit_code, tests, require_metrics):
    # A missing filter silently selects zero Rust tests. Verify names and totals.
    summary = f"test result: ok. {len(tests)} passed; 0 failed; 0 ignored;"
    names = re.findall(r"^test (\S+) \.\.\.", output, re.M)
    ok = exit_code == 0 and summary in output and sorted(names) == sorted(tests)
    rows = FIFO.findall(output)
    if require_metrics:
        dfa = DFA.findall(output)
        # A malformed second record must not disappear during regex matching.
        if (len(rows) != 1 or len(dfa) != 1
                or len(re.findall(r"^fifo_ns\b", output, re.M)) != 1
                or len(re.findall(r"^dfa_ns\b", output, re.M)) != 1):
            return False, None, None
        values = dict(zip(FIELDS, map(int, rows[0])))
        ok = ok and all(0 < values[key] < LIMIT_NS for key in ("push", "pop"))
        wall, cpu = map(int, dfa[0])
        ok = ok and 0 < wall < LIMIT_NS and cpu > 0
        return ok, values, {"wall": wall, "cpu": cpu}
    return ok, None, None


def contention_sample(output):
    """The elapsed interval includes thread creation, transfer and joins."""
    rows = [line for line in output.splitlines() if line.startswith("fifo_mpmc ")]
    if len(rows) != 1:
        return None
    match = re.fullmatch(r"fifo_mpmc producers=4 consumers=2 items=4000 wall_ns=([1-9][0-9]{0,19})", rows[0])
    if not match:
        return None
    return {"producers": 4, "consumers": 2, "items": 4000, "wall_ns": int(match[1])}


def ingress_sample(output):
    """Validate a single Linux observation without imposing a timing budget."""
    rows = [line for line in output.splitlines() if line.startswith("fifo_ingress_ns ")]
    if len(rows) != 1:
        return None
    match = re.fullmatch(
        r"fifo_ingress_ns workers=4 items=100000 idle_wall=([0-9]{1,20}) idle_cpu=([0-9]{1,20}) "
        r"submit=([0-9]{1,20}) total=([0-9]{1,20})", rows[0])
    if not match:
        return None
    wall, cpu, submit, total = map(int, match.groups())
    if not wall or not 0 < submit <= total:
        return None
    return {"workers": 4, "items": 100000, "idle_wall": wall, "idle_cpu": cpu,
            "submit": submit, "total": total}


def trial(binary, tests, report, label):
    command = [str(binary.resolve()), "--test-threads=1", "--exact", "--nocapture", *tests]
    before = snapshot()
    started = time.monotonic_ns()
    try:
        process = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=120, check=False)
        raw, code = process.stdout, process.returncode
    except subprocess.TimeoutExpired as exc:
        raw, code = exc.stdout or b"", 124
    except OSError as exc:
        raw, code = str(exc).encode(), 126
    elapsed = time.monotonic_ns() - started
    after = snapshot()
    (report / f"{label}.log").write_bytes(raw)
    output = raw.decode(errors="replace")
    print(output, flush=True)
    ok, values, dfa = assess(output, code, tests, tests == TIMING and sys.platform == "linux")
    row = {"label": label, "exit": code, "pass": ok, "fifo_ns": values, "dfa_ns": dfa,
           "process_wall_ns": elapsed, "before": before, "after": after}
    if tests == BEHAVIOR:
        row["fifo_mpmc"] = contention_sample(output)
        ok = ok and row["fifo_mpmc"] is not None
        if sys.platform == "linux":
            row["fifo_ingress_ns"] = ingress_sample(output)
            ok = ok and row["fifo_ingress_ns"] is not None
        row["pass"] = ok
    with (report / "results.jsonl").open("a") as out:
        print(json.dumps(row), file=out)
    print(f"{label} exit={code} pass={ok}", flush=True)
    return ok


def run(directory, report, source, lane, profiles):
    report.mkdir(parents=True, exist_ok=False)
    host = {"source": source, "lane": lane, "kernel": platform.release(),
            "run": os.getenv("GITHUB_RUN_ID"), "attempt": os.getenv("GITHUB_RUN_ATTEMPT"),
            "profiles": {}, "resources": snapshot()}
    cpuinfo = Path("/proc/cpuinfo")
    host["cpu"] = platform.machine()
    if cpuinfo.is_file():
        host["cpu"] = cpuinfo.read_text().split("\n\n", 1)[0]
    if shutil.which("lscpu"):
        info = subprocess.run(["lscpu"], capture_output=True, text=True,
                              env={**os.environ, "LC_ALL": "C"}, check=False)
        if info.returncode == 0:
            host["cpu"] = info.stdout
    print(host["cpu"])
    for profile in profiles:
        metadata = json.loads((directory / f"{profile}.json").read_text())
        binary = directory / profile
        if (metadata["source"] != source or metadata["profile"] != profile
                or metadata["lock"] != digest(Path("Cargo.lock")) or metadata["sha256"] != digest(binary)):
            raise ValueError(f"{profile} identity mismatch")
        binary.chmod(0o700)
        host["profiles"][profile] = metadata
        print(profile, metadata["sha256"], flush=True)
    (report / "host.json").write_text(json.dumps(host, indent=2))
    # Counterbalance profile order across lanes. No warmup or adaptive stopping.
    results = []
    for number in range(1, 4):
        order = profiles if (lane + number) % 2 == 0 else profiles[::-1]
        for profile in order:
            results.append(trial(directory / profile, TIMING, report, f"{profile}-{number}"))
    for profile in profiles:
        results.append(trial(directory / profile, BEHAVIOR, report, f"{profile}-behavior"))
    return all(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["build", "run"])
    parser.add_argument("directory", type=Path)
    parser.add_argument("--source", required=True)
    parser.add_argument("--profile", choices=PROFILES)
    parser.add_argument("--lane", type=int, default=1)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    profiles = (args.profile,) if args.profile else PROFILES
    if args.command == "build":
        for profile in profiles:
            build(args.directory, profile, args.source)
        return 0
    if args.report is None:
        parser.error("run needs a fresh --report directory")
    return 0 if run(args.directory, args.report, args.source, args.lane, profiles) else 1


if __name__ == "__main__":
    sys.exit(main())
