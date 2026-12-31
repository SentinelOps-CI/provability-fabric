# SPDX-License-Identifier: Apache-2.0
"""Failure controls for Paper Conformance measurements."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts import paper_benchmarks as paper


class PaperBenchmarks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_require_complete_finite_estimates(self):
        with self.assertRaises(ValueError):
            paper.collect(self.root)
        for group, cases in paper.GROUPS.items():
            for case in cases:
                file = self.root / group / case / "new" / "estimates.json"
                file.parent.mkdir(parents=True)
                file.write_text(json.dumps({s: {"point_estimate": 1.5} for s in ("mean", "median")}))
        self.assertEqual(len(paper.collect(self.root)), 32)
        for value in (0, -1, True, None, "1", float("inf"), float("nan")):
            with self.subTest(value=value), self.assertRaises(ValueError):
                file.write_text(json.dumps({"mean": {"point_estimate": value}}))
                paper.collect(self.root)
        file.unlink()
        with self.assertRaises(ValueError):
            paper.collect(self.root)

    def test_cargo_failure_propagates_and_removes_stale_report(self):
        report = self.root / "performance_report.json"
        report.write_text("stale")
        failure = subprocess.CalledProcessError(101, "cargo")
        with patch.object(paper, "Path", return_value=report), \
                patch.object(paper.subprocess, "run", side_effect=failure) as run:
            with self.assertRaises(subprocess.CalledProcessError):
                paper.main()
            self.assertTrue(run.call_args.kwargs["check"])
        self.assertFalse(report.exists())
