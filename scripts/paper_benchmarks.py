#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the Paper suite and collect fresh Criterion estimates in nanoseconds."""
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

# Explicit coverage prevents a successful empty or filtered run from qualifying.
GROUPS = {
    "hot_path_performance": (
        "dfa_hot_path_step", "ifc_declassify_operation", "rate_limit_check",
        "ring_buffer_push_pop", "arcswap_policy_update",
    ),
    "sub_millisecond_performance": (
        "dfa_step_100k_ops", "ifc_bitset_operations", "rate_limit_hot_path",
        "ring_buffer_high_throughput", "async_signing_pipeline",
    ),
    "memory_efficiency": ("dfa_memory_layout", "ifc_bitset_memory", "ring_buffer_memory"),
    "concurrency_performance": (
        "multithreaded_dfa", "concurrent_rate_limiting", "concurrent_ring_buffer",
    ),
    "core_performance": (
        "ed25519_batch_verification", "policy_evaluation", "content_scanning",
        "database_queries", "network_io",
    ),
    "wasm_performance": ("wasm_function_call", "wasm_memory_ops"),
    "crypto_performance": ("sha256_hashing", "blake3_hashing", "aes_encryption", "aes_decryption"),
    "resource_performance": ("memory_allocation", "cpu_intensive", "concurrent_ops"),
    "regression_detection": ("critical_path_throughput", "memory_efficiency"),
}


def collect(root: Path) -> dict:
    """Reject missing cases, renamed groups and invalid durations."""
    expected = {f"{group}/{case}" for group, cases in GROUPS.items() for case in cases}
    observed = {
        file.parents[1].relative_to(root).as_posix(): file
        for file in root.glob("*/*/new/estimates.json")
    }
    if expected != observed.keys():
        raise ValueError(f"Criterion case mismatch: {sorted(expected ^ observed.keys())}")
    results = {}
    for case, file in sorted(observed.items()):
        estimates = json.loads(file.read_text(encoding="utf-8"))
        for statistic in ("mean", "median"):
            value = estimates[statistic]["point_estimate"]
            if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
                raise ValueError(f"Invalid {statistic} for {case}")
        results[case] = estimates
    return results


def main() -> None:
    report = Path("performance_report.json")
    report.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory() as directory:
        subprocess.run(
            ["cargo", "bench", "--locked", "-p", "provability-fabric-bench",
             "--bench", "performance_benchmarks", "--", "--quick", "--noplot"],
            env={**os.environ, "CRITERION_HOME": directory},
            check=True,
        )
        results = collect(Path(directory))
    data = {"unit": "ns", "estimates": results}
    report.write_text(json.dumps(data, allow_nan=False, indent=2) + "\n", encoding="utf-8")
    print(f"Recorded {len(results)} Criterion cases")


if __name__ == "__main__":
    main()
