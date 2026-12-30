# SPDX-License-Identifier: Apache-2.0
# Copyright 2025 Provability-Fabric Contributors
"""Isolated CLI contracts. Performance and privacy reports use synthetic workloads."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer

import pytest

ROOT = Path(__file__).resolve().parents[2]


def run(directory, *args, status=0):
    """Fail on missing executables, timeouts and unexpected exit codes."""
    result = subprocess.run(
        args, cwd=directory, text=True, capture_output=True, timeout=90,
        env={**os.environ, "SENTINELOPS_API_URL": "http://127.0.0.1:1",
             "NO_PROXY": "127.0.0.1,localhost"},
    )
    assert result.returncode == status, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout + result.stderr


@pytest.fixture(scope="session")
def cli(tmp_path_factory):
    binary = tmp_path_factory.mktemp("bin") / ("pf.exe" if os.name == "nt" else "pf")
    subprocess.run(["go", "build", "-mod=readonly", "-o", binary, "."],
                   cwd=ROOT / "core/cli/pf", timeout=600, check=True)
    return binary


def test_cli_commands(cli, tmp_path):
    for command in ("", "bundle", "bundle pack", "bundle verify", "run", "audit", "performance"):
        assert "Usage:" in run(tmp_path, cli, *command.split(), "--help")


def test_bundle_operations(cli, tmp_path):
    template = tmp_path / "spec-templates/v1"
    template.mkdir(parents=True)
    shutil.copyfile(ROOT / "spec-templates/v1/spec.yaml", template / "spec.yaml")
    run(tmp_path, cli, "init", "sample")
    archive = tmp_path / "sample.tar.gz"
    run(tmp_path, cli, "bundle", "pack", "bundles/sample", "-o", archive)
    with tarfile.open(archive, "r:gz") as packed:
        assert packed.extractfile("spec.yaml").read() == (template / "spec.yaml").read_bytes()
    digest = "sha256:" + hashlib.sha256(archive.read_bytes()).hexdigest()
    assert digest in run(tmp_path, cli, "bundle", "verify", archive)
    assert digest in run(tmp_path, cli, "bundle", "show-id", archive)


def test_execution_and_replay(cli, tmp_path):
    (tmp_path / "spec.json").write_text(json.dumps({"name": "sample", "tools": [{"name": "log"}]}))
    args = (cli, "run", "--bundle", ".")
    run(tmp_path, *args, "--seed", "42", "--record-fixtures")
    path = tmp_path / "fixtures/fixture_42.json"
    record = json.loads(path.read_text())
    assert (record["seed"], record["tools_executed"], record["execution_id"]) == (42, 1, "exec_42")
    assert record["duration"] > 0
    # Exercise the actual drift decision without assuming identical host timings.
    record["duration"] = 3600 * 10**9
    path.write_text(json.dumps(record))
    output = run(tmp_path, *args, "--replay", "--fixture-path", path, status=1)
    assert "execution drift exceeds threshold" in output


def test_audit_functionality(cli, tmp_path):
    calls = []

    class Ledger(BaseHTTPRequestHandler):
        def do_POST(self):
            request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            calls.append((self.path, request))
            rows = [{"hash": "first", "previousHash": "", "verified": True},
                    {"hash": "second", "previousHash": "first" if len(calls) == 1 else "broken",
                     "verified": True}]
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.end_headers()
            self.wfile.write(json.dumps({"data": {"hashChain": rows}}).encode())

    with HTTPServer(("127.0.0.1", 0), Ledger) as server:
        worker = threading.Thread(target=server.serve_forever)
        worker.start()
        try:
            args = (cli, "audit", "--verify-chain", "--ledger-url", f"http://127.0.0.1:{server.server_port}")
            assert "Verified signatures: 2" in run(tmp_path, *args)
            assert "1 broken links" in run(tmp_path, *args, status=1)
        finally:
            server.shutdown()
            worker.join()
    assert len(calls) == 2
    assert all(path == "/graphql" and "hashChain" in body["query"] for path, body in calls)


def test_performance_measurement(cli, tmp_path):
    args = (cli, "performance", "--duration", "1", "--concurrency", "3")
    assert "TPS=" in run(tmp_path, *args, "--smoke")
    for mode in ([], ["--measure-sidecar"]):
        report = tmp_path / ("sidecar.json" if mode else "baseline.json")
        run(tmp_path, *args, *mode, "--output", report)
        data = json.loads(report.read_text())
        assert ("sidecar_metrics" in data) == bool(mode)
        for key in ["baseline_metrics"] + (["sidecar_metrics"] if mode else []):
            metrics = data[key]
            assert metrics["concurrency"] == 3 and metrics["total_requests"] > 0
            assert metrics["successful_requests"] + metrics["failed_requests"] == metrics["total_requests"]


def test_privacy_tests(tmp_path):
    run(tmp_path, sys.executable, ROOT / "tests/privacy/privacy_burn_down.py",
        "--tenant-id", "integration", "--run-privacy-tests")
    report, = tmp_path.glob("privacy_test_report_integration_*.json")
    data = json.loads(report.read_text())
    summary = data["test_summary"]
    assert summary["total_tests"] == summary["passed"] == len(data["test_results"]) > 0
    assert summary["critical_leaks"] == summary["detection_bypasses"] == summary["failed"] == 0
    assert all(row["success"] and not row["pii_leaks_detected"] for row in data["test_results"])


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v"]))
