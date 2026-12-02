# SPDX-License-Identifier: Apache-2.0
"""Run the unchanged release FIFO test on one independently chosen machine.

Run only a reviewed, clean checkout in a disposable environment. A hosted
runner label or self-declared profile is not a deployment hardware attestation.
"""
import argparse
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

TEST = "concurrency::tests::test_performance_benchmark"
ROUNDS = 20
THRESHOLD_NS = 1_000_000
SCALE = {"ns": 1, "µs": 1000, "ms": 1000000, "s": 1000000000}
OVERRIDES = ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS",
             "RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
             "CARGO_PROFILE_RELEASE_OPT_LEVEL", "CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS",
             "CARGO_BUILD_TARGET", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS")


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def command(args, *, cwd, env=None, timeout=60):
    return subprocess.run(args, cwd=cwd, env=env, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          check=False)


def checked(args, *, cwd, env=None, timeout=60):
    result = command(args, cwd=cwd, env=env, timeout=timeout)
    if result.returncode:
        raise RuntimeError("command failed: " + args[0])
    return result.stdout


def timing(log, operation):
    values = re.findall(r"100k " + operation +
                        r" operations: (\d+(?:\.\d+)?)(ns|µs|ms|s)(?=\s|$)", log)
    if len(values) != 1:
        raise ValueError("missing or ambiguous timing")
    number, unit = values[0]
    ns = Decimal(number) * SCALE[unit]
    if ns != ns.to_integral_value() or not 0 < ns <= 10**15:
        raise ValueError("invalid timing")
    return int(ns)


def adjudicate(log, code):
    try:
        push, pop = timing(log, "push"), timing(log, "pop")
    except ValueError:
        return {"push_ns": None, "pop_ns": None, "exit_code": code, "accepted": False}
    accepted = (type(code) is int and code == 0 and
                len(re.findall(r"running 1 test\b", log)) == 1 and
                len(re.findall(r"test result: ok\. 1 passed; 0 failed; 0 ignored", log)) == 1
                and push < THRESHOLD_NS and pop < THRESHOLD_NS)
    return {"push_ns": push, "pop_ns": pop, "exit_code": code, "accepted": accepted}


def host_snapshot(root):
    files = ("/proc/loadavg", "/proc/self/cgroup", "/sys/fs/cgroup/cpu.max",
             "/sys/fs/cgroup/cpu.stat", "/sys/fs/cgroup/cpuset.cpus.effective",
             "/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor")
    return {
        "affinity": sorted(os.sched_getaffinity(0)),
        "uname": list(os.uname()),
        "lscpu": json.loads(checked(["lscpu", "-J"], cwd=root)),
        "files": {name: Path(name).read_text() if Path(name).is_file() else None for name in files},
    }


def verify_checkout(root, expected):
    if checked(["git", "rev-parse", "HEAD"], cwd=root).decode().strip() != expected:
        raise RuntimeError("wrong source revision")
    if checked(["git", "status", "--porcelain", "--untracked-files=all"], cwd=root):
        raise RuntimeError("dirty checkout")


def qualify(root, expected, profile, out):
    verify_checkout(root, expected)
    if any(os.environ.get(key) for key in OVERRIDES):
        raise RuntimeError("compiler or profile override present")
    if out == root or root in out.parents:
        raise ValueError("evidence directory must be outside checkout")
    out.mkdir(parents=False, exist_ok=False)
    identity = {
        "contract": "pf-fifo-machine-qualification-v1",
        "source": expected, "hardware_profile_claim": profile,
        "rounds": ROUNDS, "threshold_ns": THRESHOLD_NS,
        "lock_sha256": sha(root / "Cargo.lock"),
        "cargo_config_sha256": sha(root / ".cargo/config.toml"),
        "rust_toolchain_sha256": sha(root / "rust-toolchain.toml"),
        "rustc": checked(["rustc", "--version", "--verbose"], cwd=root).decode(),
        "cargo": checked(["cargo", "--version"], cwd=root).decode(),
        "host_before": host_snapshot(root),
    }
    (out / "identity.json").write_text(json.dumps(identity, indent=2) + "\n")
    rows = []
    with tempfile.TemporaryDirectory(prefix="pf-fifo-target-") as target:
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = target
        build = subprocess.run(
            ["cargo", "test", "--locked", "--release", "-p", "sidecar-watcher",
             "--lib", "--no-run", "--message-format=json"], cwd=root, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=1500, check=False)
        (out / "build.jsonl").write_bytes(build.stdout)
        (out / "build.stderr").write_bytes(build.stderr)
        if build.returncode:
            raise RuntimeError("locked optimized build failed")
        records = [json.loads(line) for line in build.stdout.splitlines()]
        selected = [row for row in records if row.get("reason") == "compiler-artifact"
                    and row.get("target", {}).get("name") == "sidecar_watcher"
                    and row.get("profile", {}).get("test") is True and row.get("executable")]
        if len(selected) != 1:
            raise RuntimeError("ambiguous optimized test executable")
        record = selected[0]
        if record["profile"].get("debug_assertions") is not False or record["profile"].get("opt_level") in (None, "0"):
            raise RuntimeError("nonoptimized test executable")
        binary = Path(record["executable"]).resolve(strict=True)
        if Path(target).resolve() not in binary.parents:
            raise RuntimeError("test executable outside isolated build")
        identity["binary_sha256"] = sha(binary)
        identity["build_profile"] = record["profile"]
        inventory = checked([str(binary), "--list"], cwd=root)
        (out / "tests.txt").write_bytes(inventory)
        if inventory.decode().splitlines().count(TEST + ": test") != 1:
            raise RuntimeError("original benchmark missing")
        (out / "identity.json").write_text(json.dumps(identity, indent=2) + "\n")
        for index in range(1, ROUNDS + 1):
            try:
                result = command([str(binary), TEST, "--exact", "--test-threads=1", "--nocapture"],
                                 cwd=root, timeout=60)
                raw, code = result.stdout, result.returncode
            except subprocess.TimeoutExpired as exc:
                raw, code = exc.stdout or b"", None
            (out / f"round-{index:02d}.log").write_bytes(raw)
            row = {"round": index, **adjudicate(raw.decode("utf-8", errors="replace"), code)}
            rows.append(row)
            print(json.dumps(row), flush=True)
        if sha(binary) != identity["binary_sha256"]:
            raise RuntimeError("test executable changed")
    verify_checkout(root, expected)
    if sha(root / "Cargo.lock") != identity["lock_sha256"]:
        raise RuntimeError("lockfile changed")
    summary = {"source": expected, "rounds": rows,
               "host_after": host_snapshot(root),
               "accepted": len(rows) == ROUNDS and all(row["accepted"] for row in rows)}
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return 0 if summary["accepted"] else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True)
    parser.add_argument("--hardware-profile", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9a-f]{40}", args.source) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,128}", args.hardware_profile):
        parser.error("invalid source or hardware profile")
    return qualify(Path.cwd().resolve(), args.source, args.hardware_profile, args.out.resolve())


if __name__ == "__main__":
    raise SystemExit(main())
