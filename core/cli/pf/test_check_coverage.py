# SPDX-License-Identifier: Apache-2.0
"""Regression tests for the Go CLI coverage gate."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_coverage import check, coverage


class CoverageTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def profile(self, name, rows):
        path = self.root / name
        path.write_text("mode: set\n" + rows, encoding="utf-8")
        return path

    def test_merge_and_threshold(self):
        unit = self.profile("unit", "pf/main.go:1.1,2.1 9 0\npf/main.go:2.1,3.1 1 0\n")
        cli = self.profile("cli", "pf/main.go:1.1,2.1 9 1\n")
        self.assertEqual(coverage([unit, cli]), (9, 10))
        self.assertEqual(check([unit, cli], "true"), 0)
        self.assertEqual(check([unit], "true"), 1)
        self.assertEqual(check([unit], "false"), 0)
        self.assertEqual(check([cli], "true"), 0)

    def test_rounding_cannot_pass(self):
        profile = self.profile("rounded", "pf/a.go:1.1,2.1 8999 1\npf/a.go:2.1,3.1 1001 0\n")
        self.assertEqual(check([profile], "true"), 1)

    def test_reject_invalid_evidence(self):
        for rows in ("", "invalid\n", "pf/a.go:1.1,2.1 0 0\n",
                     "pf/a.go:1.1,2.1 1 0\npf/a.go:1.1,2.1 2 1\n"):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                coverage([self.profile("bad", rows)])
        with self.assertRaises(ValueError):
            check([], "yes")
