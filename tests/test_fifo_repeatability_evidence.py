# SPDX-License-Identifier: Apache-2.0
import csv
import io
from pathlib import Path
import tempfile
import unittest

from tools.ci.fifo_repeatability_evidence import (
    IMPLEMENTATIONS, STATES, ROUNDS, adjudicate, adjudicate_trial, nanoseconds, paired,
)


def trial(push="372.85µs", pop="421.212µs", passed=True):
    result = ("ok. 1 passed; 0 failed" if passed else "FAILED. 0 passed; 1 failed")
    return ("running 1 test\n"
            "test concurrency::tests::test_performance_benchmark ... 100k push operations: " + push + "\n"
            "100k pop operations: " + pop + "\n"
            "test result: " + result + "; 0 ignored; 0 measured; 191 filtered out; finished in 0.00s\n").encode()


def diagnostic():
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["implementation", "allocation_state", "round", "push_ns", "pop_ns"])
    for name in IMPLEMENTATIONS:
        for state in STATES:
            for i in ROUNDS:
                writer.writerow([name, state, i, 100+i, 200+i])
    return out.getvalue().encode()


class FIFOEvidenceTests(unittest.TestCase):
    def test_exact_duration_and_threshold(self):
        self.assertEqual(nanoseconds("1.383551ms"), 1383551)
        self.assertEqual(nanoseconds("522.204µs"), 522204)
        self.assertEqual(adjudicate_trial(trial(),"pass")["pop_ns"],421212)
        self.assertEqual(adjudicate_trial(trial("1ms","999999ns",False),"fail")["outcome"],"fail")
        for value in ("0ns","1.1ns","NaNms","61s","1 us"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                nanoseconds(value)

    def test_gate_must_agree_with_observations(self):
        for raw, verdict in ((trial("1ms","999999ns"),"pass"),
                             (trial(),"fail"),(trial()+trial(),"pass"),
                             (trial().replace(b"running 1 test",b"running 2 tests"),"pass"),
                             (trial().replace(b"1 passed",b"0 passed"),"pass")):
            with self.subTest(verdict=verdict), self.assertRaises(ValueError):
                adjudicate_trial(raw,verdict)

    def test_paired_population(self):
        raw = diagnostic()
        result = paired(raw)
        self.assertEqual(result["row_count"],310)
        self.assertEqual(result["cells"][0]["median_push_ns"],115)
        lines = raw.splitlines(keepends=True)
        for changed in (b"".join(lines[:-1]),raw+lines[-1],raw.replace(b"production,fresh,0,",b"unknown,fresh,0,")):
            with self.assertRaises(ValueError):
                paired(changed)

    def test_complete_failed_campaign_is_retained(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            pins = dict(source="a"*40,tree="b"*40,run="1",attempt="2",replica="3")
            (directory/"environment.txt").write_text(
                pins["source"]+"\n"+pins["tree"]+"\nlock\ntoolchain\nrun=1 attempt=2 replica=3\n")
            (directory/"outcomes.csv").write_text("1,pass\n2,pass\n3,fail\n4,pass\n5,pass\n")
            (directory/"paired.csv").write_bytes(diagnostic())
            for i in range(1,6):
                (directory/f"trial-{i}.txt").write_bytes(
                    trial("1ms","1ms",False) if i==3 else trial())
            report = adjudicate(directory,**pins)
            self.assertEqual(len(report["trials"]),5)
            self.assertFalse(report["all_original_gates_passed"])
            self.assertFalse(report["representative_hardware_established"])
            with self.assertRaises(ValueError):
                adjudicate(directory,**(pins|{"replica":"1"}))
            (directory/"outcomes.csv").write_text("1,pass\n")
            with self.assertRaises(ValueError):
                adjudicate(directory,**pins)


if __name__ == "__main__":
    unittest.main()
