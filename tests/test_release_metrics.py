# SPDX-License-Identifier: Apache-2.0
"""Disposable signatures exercise the release validator, never a deployment."""
import json
import unittest
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

from scripts.verify_release_metrics import BUDGETS, verify


class ReleaseContract(unittest.TestCase):
    def setUp(self):
        self.signer = Ed25519PrivateKey.generate()
        self.key = self.signer.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
        self.report = dict(
            schema="pf-release/v1", repository="org/repo", sha="a" * 40, version="v1",
            start=1000, end=87400, certificates=20, ni_passed=20,
            p95_ms=2000, p99_ms=4000, requests=1000, errors=1,
            sessions=100, complete_sessions=99, injection_cases=100, blocked_cases=95,
            abac_violations=0, pii_detected=0, component_ms=BUDGETS.copy(),
        )

    def check(self, raw, signature=None):
        return verify(raw, signature or self.signer.sign(raw), self.key, "org/repo", "a" * 40, "v1", 87500)

    def test_exact_limits_and_authentication(self):
        raw = json.dumps(self.report).encode()
        self.assertEqual(len(self.check(raw)), 64)
        with self.assertRaises(InvalidSignature):
            self.check(raw + b" ", self.signer.sign(raw))
        with self.assertRaises(InvalidSignature):
            self.check(raw, Ed25519PrivateKey.generate().sign(raw))
        with self.assertRaises(ValueError):
            self.check(b'{"errors":0,' + raw[1:])

    def test_lean_numeric_contract(self):
        fields = ("start", "end", "certificates", "ni_passed", "requests", "errors",
                  "p95_ms", "p99_ms", "sessions", "complete_sessions", "injection_cases",
                  "blocked_cases", "abac_violations", "pii_detected")
        components = ("plan", "retrieval", "policy", "egress", "replay")
        rows = (Path(__file__).parent / "lean/release-cases.csv").read_text().splitlines()
        self.assertEqual(len(rows), 66)
        for index, row in enumerate(rows):
            with self.subTest(case=index):
                now, *values, expected = map(int, row.split(","))
                self.assertIn(expected, (0, 1))
                report = self.report | dict(zip(fields, values[:len(fields)], strict=True))
                report["component_ms"] = dict(zip(components, values[len(fields):], strict=True))
                raw = json.dumps(report).encode()
                try:
                    verify(raw, self.signer.sign(raw), self.key, "org/repo", "a" * 40, "v1", now)
                except ValueError:
                    accepted = False
                else:
                    accepted = True
                self.assertEqual(accepted, bool(expected))

    def test_stale_report(self):
        raw = json.dumps(self.report).encode()
        with self.assertRaises(ValueError):
            verify(raw, self.signer.sign(raw), self.key, "org/repo", "a" * 40, "v1", 91001)

    def test_signed_but_unacceptable(self):
        for changes in [
            dict(sha="b" * 40), dict(repository="elsewhere"), dict(version="v2"),
            dict(start=0, end=86399), dict(start=1200, end=87600),
            dict(ni_passed=19), dict(errors=2), dict(requests=0, errors=0),
            dict(p95_ms=2001), dict(p99_ms=4001), dict(p99_ms=1000),
            dict(complete_sessions=98), dict(complete_sessions=101), dict(blocked_cases=94),
            dict(abac_violations=1), dict(pii_detected=50001), dict(errors=False),
            dict(component_ms={}), dict(component_ms=BUDGETS | {"policy": 121}),
        ]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.check(json.dumps(self.report | changes).encode())
        for field in self.report:
            with self.subTest(missing=field), self.assertRaises(ValueError):
                self.check(json.dumps({k: v for k, v in self.report.items() if k != field}).encode())
