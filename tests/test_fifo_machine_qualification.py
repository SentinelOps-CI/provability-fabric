# SPDX-License-Identifier: Apache-2.0
import unittest
from tools.ci.fifo_machine_qualification import adjudicate, timing


class FifoMachineQualificationTests(unittest.TestCase):
    def record(self, push="999.999µs", pop="900µs"):
        return ("running 1 test\n100k push operations: " + push +
                "\n100k pop operations: " + pop +
                "\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured\n")

    def test_exact_units_and_strict_bound(self):
        self.assertEqual(timing(self.record(), "push"), 999999)
        self.assertTrue(adjudicate(self.record(), 0)["accepted"])
        for duration in ("1ms", "1000µs", "1000000ns", "0.001s", "1.01ms"):
            with self.subTest(duration=duration):
                self.assertFalse(adjudicate(self.record(push=duration), 0)["accepted"])

    def test_nonexecution_or_missing_evidence_rejects(self):
        for log, code in ((self.record(), 1), (self.record(), None),
                          (self.record(), True), ("running 0 tests", 0),
                          (self.record() + self.record(), 0),
                          (self.record().replace("0 ignored", "1 ignored"), 0),
                          (self.record(push="0ns"), 0)):
            with self.subTest(log=log, code=code):
                self.assertFalse(adjudicate(log, code)["accepted"])


if __name__ == "__main__":
    unittest.main()
