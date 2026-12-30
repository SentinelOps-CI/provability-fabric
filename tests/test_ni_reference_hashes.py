# SPDX-License-Identifier: Apache-2.0
"""NI source identity and decision consistency across flat monitor records."""

import json
import tempfile
import unittest
from pathlib import Path

from tools.verify_ni_bridge import NIBridgeVerifier


class NIReferenceTests(unittest.TestCase):
    def setUp(self):
        self.verifier = NIBridgeVerifier(strict_mode=True)
        self.refs = self.verifier.expected_hashes
        self.record = {
            "permit_decision": "accept",
            "epoch": 1,
            "path_witness_ok": True,
            "label_derivation_ok": True,
            "proof_hashes": self.refs.copy(),
        }

    def check(self, record):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "record.json"
            path.write_text(json.dumps(record), encoding="utf-8")
            return self.verifier._verify_certificate(path)["verification_passed"]

    def test_complete_references(self):
        self.assertTrue(self.check(self.record))
        self.assertEqual(len(self.refs), 4)
        self.assertFalse(self.check({**self.record, "proof_hashes": None}))
        self.assertFalse(self.check({k: v for k, v in self.record.items() if k != "proof_hashes"}))
        for key in self.refs:
            with self.subTest(key=key):
                refs = self.refs.copy()
                del refs[key]
                self.assertFalse(self.check({**self.record, "proof_hashes": refs}))
                refs[key] = "f" * 64
                self.assertFalse(self.check({**self.record, "proof_hashes": refs}))

    def test_decision_fields(self):
        for epoch in [0, -1, 0.5, True, "1"]:
            self.assertFalse(self.check({**self.record, "epoch": epoch}))
        for key in ["path_witness_ok", "label_derivation_ok"]:
            self.assertFalse(self.check({**self.record, key: False}))
            self.assertFalse(self.check({**self.record, key: 1}))
            self.assertTrue(self.check({**self.record, key: False, "permit_decision": "reject"}))

    def test_bridge_consistency(self):
        guarantee = {
            "theorem_reference": "ni-bridge",
            "global_ni_claim": "global_non_interference",
            "local_checks_ok": True,
            "proof_verification": True,
            "proof_hashes": self.refs.copy(),
        }
        self.record["ni_monitor"] = {
            "prefixes": ["p"],
            "active_sessions": ["s"],
            "violation_count": 0,
            "bridge_guarantee": guarantee,
        }
        self.assertTrue(self.check(self.record))
        for key in guarantee.copy():
            value = guarantee.pop(key)
            self.assertFalse(self.check(self.record), key)
            guarantee[key] = value
        guarantee["theorem_reference"] = "unrelated"
        self.assertFalse(self.check(self.record))

    def test_missing_source_is_an_error(self):
        with tempfile.TemporaryDirectory() as directory:
            self.verifier.repo_root = Path(directory)
            with self.assertRaises(FileNotFoundError):
                self.verifier._load_expected_hashes()
