# SPDX-License-Identifier: Apache-2.0
"""Bounded exhaustive and negative controls for synthetic evidence predicates."""
import itertools
import unittest
from tools.ci.release_evidence_model import PREDICATES, REQUIRED, model_accepts


def complete():
    return [(name, dict.fromkeys(PREDICATES, True)) for name in sorted(REQUIRED)]


class ReleaseEvidenceModelTests(unittest.TestCase):
    def test_all_obligation_masks(self):
        for mask in itertools.product((False, True), repeat=len(REQUIRED)):
            rows = complete()
            for (_, checks), passed in zip(rows, mask):
                checks["passed"] = passed
            self.assertEqual(model_accepts(rows), all(mask), mask)

    def test_all_predicate_masks_per_obligation(self):
        fields = sorted(PREDICATES)
        for index in range(len(REQUIRED)):
            for mask in itertools.product((False, True), repeat=len(fields)):
                rows = complete()
                name, _ = rows[index]
                rows[index] = (name, dict(zip(fields, mask)))
                self.assertEqual(model_accepts(rows), all(mask), (name, mask))

    def test_all_coverage_subsets(self):
        rows = complete()
        for mask in itertools.product((False, True), repeat=len(rows)):
            subset = [row for row, keep in zip(rows, mask) if keep]
            self.assertEqual(model_accepts(subset), all(mask), mask)

    def test_reject_duplicate_unknown_and_missing_fields(self):
        rows = complete()
        self.assertFalse(model_accepts(rows + [rows[0]]))
        self.assertFalse(model_accepts(rows + [("unknown", rows[0][1])]))
        for name, _ in rows:
            for field in PREDICATES:
                changed = complete()
                checks = dict.fromkeys(PREDICATES - {field}, True)
                changed = [(n, checks if n == name else c) for n, c in changed]
                self.assertFalse(model_accepts(changed), (name, field))
        rows[0][1]["extra"] = True
        self.assertFalse(model_accepts(rows))

    def test_reject_non_boolean_and_malformed_rows(self):
        for value in (1, 0, "true", None, [], {}):
            rows = complete()
            rows[0][1]["fresh"] = value
            self.assertFalse(model_accepts(rows))
        for rows in (None, {}, (), ["invalid"], [(None, {})], [("slo", [])]):
            self.assertFalse(model_accepts(rows))

    def test_order_does_not_change_decision(self):
        self.assertTrue(model_accepts(complete()))
        self.assertTrue(model_accepts(list(reversed(complete()))))


if __name__ == "__main__":
    unittest.main()
