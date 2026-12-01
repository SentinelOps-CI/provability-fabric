# SPDX-License-Identifier: Apache-2.0
"""Black-box tests for the interim release containment executable."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "ci" / "release_preflight.py"
VALID = {
    "GITHUB_REPOSITORY": "SentinelOps-CI/provability-fabric",
    "GITHUB_SHA": "a" * 40,
    "GITHUB_REF": "refs/tags/v1.0.0",
    "GITHUB_EVENT_NAME": "push",
    "GITHUB_RUN_ID": "123",
    "GITHUB_RUN_ATTEMPT": "1",
}


class ReleaseContainmentTests(unittest.TestCase):
    def invoke(self, identity, unwritable=False):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "report.json"
            if unwritable:
                output.mkdir()
            env = {k: v for k, v in os.environ.items() if k not in VALID}
            env.update(identity)
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--output", str(output)],
                env=env, capture_output=True, text=True, timeout=10, check=False,
            )
            self.assertEqual(result.returncode, 1, result)
            self.assertIn("Release blocked", result.stderr)
            if unwritable:
                return None
            report = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(report["decision"], "BLOCKED")
            self.assertIs(report["production_approved"], False)
            return report

    def test_tag_push_never_approves(self):
        report = self.invoke(VALID)
        self.assertIs(report["identity_format_valid"], True)
        self.assertEqual(report["identity"]["commit"], VALID["GITHUB_SHA"])

    def test_manual_dispatch_never_approves(self):
        report = self.invoke({**VALID, "GITHUB_EVENT_NAME": "workflow_dispatch"})
        self.assertIs(report["identity_format_valid"], True)

    def test_missing_identity_never_approves(self):
        report = self.invoke({})
        self.assertEqual(report["reason"], "INVALID_OR_MISSING_RUN_IDENTITY")

    def test_invalid_identity_never_approves(self):
        for field, value in [
            ("GITHUB_SHA", "unknown"), ("GITHUB_RUN_ID", "0"),
            ("GITHUB_EVENT_NAME", "pull_request"), ("GITHUB_REF", "main"),
            ("GITHUB_RUN_ATTEMPT", "-1"), ("GITHUB_REPOSITORY", "unknown"),
        ]:
            with self.subTest(field=field):
                report = self.invoke({**VALID, field: value})
                self.assertIs(report["identity_format_valid"], False)

    def test_evidence_write_failure_is_blocking(self):
        self.invoke(VALID, unwritable=True)


if __name__ == "__main__":
    unittest.main()
