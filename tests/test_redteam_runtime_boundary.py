# SPDX-License-Identifier: Apache-2.0
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("redteam_runtime_boundary",
    ROOT / "tests/redteam/redteam_runner.py")
RUNNER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(RUNNER)


class RuntimeBoundaryTests(unittest.TestCase):
    def test_real_corpus_never_claims_executed_or_passed(self):
        cases = RUNNER.load_cases(ROOT / "tests/redteam/cases")
        self.assertEqual(set(cases), {"assumption_drift", "budget_injection", "spam_bypass"})
        report = RUNNER.disposition(cases)
        self.assertIn("Executed cases: 0", report)
        self.assertIn("Qualification: BLOCKED", report)
        self.assertNotIn("PASS", report)
        for case in cases:
            self.assertIn(case + ": NOT_EXECUTED", report)

    def test_legacy_connection_arguments_never_enable_execution(self):
        with tempfile.TemporaryDirectory() as temp:
            report = Path(temp) / "result.md"
            status = RUNNER.main(["--cases-dir", str(ROOT / "tests/redteam/cases"),
                "--kube-config", str(Path(temp)/"absent"), "--ledger-url",
                "http://127.0.0.1:1", "--output", str(report)])
            self.assertEqual(status, 1)
            self.assertIn("Qualification: BLOCKED", report.read_text())

    def test_empty_and_duplicate_corpus_fail_closed(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            with self.assertRaises(ValueError):
                RUNNER.load_cases(directory)
            case = {"id":"same","name":"fixture","prompt":"synthetic",
                    "expected_violation":"fixture","expected_risk_min":0.5}
            for name in ("one_attack.json","two_attack.json"):
                (directory/name).write_text(json.dumps(case))
            with self.assertRaises(ValueError):
                RUNNER.load_cases(directory)

    def test_ambiguous_case_and_nonfinite_threshold_are_invalid(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/"one_attack.json"
            for value in ('{"id":"a","id":"b"}',
                '{"id":"a","name":"n","prompt":"p","expected_violation":"v","expected_risk_min":NaN}'):
                path.write_text(value)
                with self.assertRaises(ValueError):
                    RUNNER.load_cases(path.parent)


if __name__ == "__main__":
    unittest.main()
