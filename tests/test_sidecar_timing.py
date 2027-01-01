# SPDX-License-Identifier: Apache-2.0
"""Regression tests for the sidecar timing runner, independent of host speed."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts import sidecar_timing as timing


INGRESS = "fifo_ingress_ns workers=4 items=100000 idle_wall=150000000 idle_cpu=0 submit=1200000 total=2100000"


def transcript(tests=timing.TIMING):
    lines = [f"test {name} ... ok" for name in tests]
    if tests == timing.TIMING:
        lines.append("dfa_ns wall=888888 cpu=888999")
        lines.append("fifo_ns push=999999 pop=777777 cas=400000 push_cpu=600000 pop_cpu=700000 cas_cpu=400001")
    if tests == timing.BEHAVIOR and sys.platform == "linux":
        lines.append(INGRESS)
    lines.append(f"test result: ok. {len(tests)} passed; 0 failed; 0 ignored; 186 filtered out;")
    return "\n".join(lines)


class EvidenceTests(unittest.TestCase):
    def test_strict_limit_and_exact_names(self):
        valid = transcript()
        self.assertTrue(timing.assess(valid, 0, timing.TIMING, True)[0])
        for bad in (
            valid.replace("999999", "1000000"),
            valid.replace("777777", "1000000"),
            valid.replace(timing.TIMING[0], timing.TIMING[1]),
            valid.replace("fifo_ns", "missing"),
            valid.replace("dfa_ns", "missing"),
            valid.replace("888888", "1000000"),
            valid.replace("888888", "0"),
            valid.replace("888999", "0"),
            valid + "\ndfa_ns wall=20 cpu=21",
            valid + "\ndfa_ns wall=corrupt",
            valid + "\nfifo_ns push=1",
            valid.replace("888999", "9" * 5000),
            valid.replace("4 passed", "3 passed"),
            valid + "\n" + valid,
        ):
            with self.subTest(output=bad):
                self.assertFalse(timing.assess(bad, 0, timing.TIMING, True)[0])
        passed, values, dfa = timing.assess(valid, 101, timing.TIMING, True)
        self.assertFalse(passed)
        self.assertEqual(values["push"], 999999)
        self.assertEqual(dfa, {"wall": 888888, "cpu": 888999})
        # CPU samples bracket the wall timer and need not fit its limit.
        self.assertTrue(timing.assess(valid.replace("888999", "1000100"), 0, timing.TIMING, True)[0])

    def test_contention_observation_is_separate_from_single_thread_gate(self):
        sample = "fifo_mpmc producers=4 consumers=2 items=4000 wall_ns=2300000"
        self.assertEqual(timing.contention_sample(sample)["wall_ns"], 2300000)
        for bad in ("", sample + "\n" + sample, sample.replace("4000", "3999"),
                    sample.replace("2300000", "0"), sample.replace("producers=4", "producers=1")):
            self.assertIsNone(timing.contention_sample(bad))
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp)
            for i, line in enumerate([sample, ""]):
                output = (transcript(timing.BEHAVIOR) + "\n" + line).encode()
                process = subprocess.CompletedProcess([], 0, stdout=output)
                with patch.object(timing.subprocess, "run", return_value=process):
                    passed = timing.trial(report / "test", timing.BEHAVIOR, report, str(i))
                self.assertEqual(passed, i == 0)
            rows = [json.loads(row) for row in (report / "results.jsonl").read_text().splitlines()]
            self.assertEqual(rows[0]["fifo_mpmc"]["items"], 4000)
            self.assertFalse(rows[1]["pass"])
            if sys.platform == "linux":
                self.assertEqual(rows[0]["fifo_ingress_ns"]["total"], 2100000)
                missing = transcript(timing.BEHAVIOR).replace(INGRESS, "") + "\n" + sample
                process = subprocess.CompletedProcess([], 0, stdout=missing.encode())
                with patch.object(timing.subprocess, "run", return_value=process):
                    self.assertFalse(timing.trial(report / "test", timing.BEHAVIOR, report, "missing"))

    def test_ingress_observation(self):
        self.assertEqual(timing.ingress_sample(INGRESS)["submit"], 1200000)
        # Process CPU may exceed wall time when workers run concurrently.
        busy = INGRESS.replace("idle_cpu=0", "idle_cpu=200000000")
        self.assertEqual(timing.ingress_sample(busy)["idle_cpu"], 200000000)
        for bad in ("", INGRESS + "\n" + INGRESS, INGRESS.replace("workers=4", "workers=1"),
                    INGRESS.replace("2100000", "1"), INGRESS.replace("submit=1200000", "submit=0"),
                    INGRESS.replace("items=100000", "items=99999")):
            self.assertIsNone(timing.ingress_sample(bad))

    def test_timeout_keeps_partial_log(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp)
            error = subprocess.TimeoutExpired("test", 120, output=b"partial")
            with patch.object(subprocess, "run", side_effect=error):
                self.assertFalse(timing.trial(report / "test", timing.TIMING, report, "test-1"))
            self.assertEqual((report / "test-1.log").read_bytes(), b"partial")
            self.assertEqual(json.loads((report / "results.jsonl").read_text())["exit"], 124)

    def test_all_trials_run_after_failure_and_reject_mismatched_binary(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for profile in timing.PROFILES:
                binary = directory / profile
                binary.write_bytes(profile.encode())
                metadata = {"profile": profile, "source": "ref", "sha256": timing.digest(binary),
                            "lock": timing.digest(Path("Cargo.lock"))}
                (directory / f"{profile}.json").write_text(json.dumps(metadata))
            with patch.object(timing, "trial", side_effect=[False] + [True] * 7) as trial:
                self.assertFalse(timing.run(directory, directory / "results", "ref", 1, timing.PROFILES))
                labels = [call.args[-1] for call in trial.call_args_list]
                self.assertEqual(labels, ["test-1", "release-1", "release-2", "test-2",
                                          "test-3", "release-3", "test-behavior", "release-behavior"])
            (directory / "release").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "identity mismatch"):
                timing.run(directory, directory / "invalid", "ref", 2, timing.PROFILES)
