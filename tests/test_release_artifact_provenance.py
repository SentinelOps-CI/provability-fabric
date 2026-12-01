# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tools.ci.github_artifact_evidence import ArtifactPolicy
from tools.ci.github_run_evidence import EvidenceError, Policy
from tools.ci.release_artifact_provenance import (
    DOMAIN, ED25519_SPKI_PREFIX, MAX_STATEMENT, ProvenancePolicy, verify_statement,
)

NOW = datetime(2026, 11, 29, 12, tzinfo=timezone.utc)


class ProvenanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = TemporaryDirectory(prefix="pf-provenance-fixtures-")
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        for name in ("trusted", "other"):
            subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519",
                            "-out", str(cls.root / name)], check=True, capture_output=True)
        der = subprocess.check_output(["openssl", "pkey", "-in", str(cls.root / "trusted"),
                                       "-pubout", "-outform", "DER"])
        if len(der) != len(ED25519_SPKI_PREFIX) + 32 or not der.startswith(ED25519_SPKI_PREFIX):
            raise RuntimeError("unexpected fixture public key format")
        run = Policy("owner/repo", 1, 2, ".github/workflows/ci.yml", "main",
                     "a" * 40, 3, 4, (("producer", ("test",)),))
        artifact = ArtifactPolicy("owner/repo", 1, 3, 5, "archive", "main",
                                  "a" * 40, "b" * 64)
        cls.policy = ProvenancePolicy(run, artifact, "v1.2.3", "c" * 64,
                                      "fixture-producer", der[-32:], 6, "producer")

    def statement(self, **updates):
        return json.dumps({**self.policy.bindings(),
                           "issued_at": "2026-11-29T11:00:00Z", **updates},
                          separators=(",", ":")).encode()

    def sign(self, statement, key="trusted", domain=DOMAIN):
        message = self.root / "message"
        signature = self.root / "signature"
        message.write_bytes(domain + statement)
        subprocess.run(["openssl", "pkeyutl", "-sign", "-inkey", str(self.root / key),
                        "-rawin", "-in", str(message), "-out", str(signature)],
                       check=True, capture_output=True)
        return signature.read_bytes()

    def verify(self, statement, signature=None, policy=None):
        return verify_statement(policy or self.policy, statement,
                                self.sign(statement) if signature is None else signature,
                                now=NOW)

    def test_native_signature(self):
        self.assertEqual(self.verify(self.statement()), "b" * 64)

    def test_wrong_key_domain_and_mutated_bytes(self):
        raw = self.statement()
        signature = self.sign(raw)
        for candidate, sig in (
            (raw, self.sign(raw, key="other")),
            (raw, self.sign(raw, domain=b"other-domain")),
            (raw + b" ", signature),
            (raw, bytes([signature[0] ^ 1]) + signature[1:]),
            (raw, signature[:-1]),
        ):
            with self.subTest(candidate=candidate, signature_length=len(sig)):
                with self.assertRaises(EvidenceError):
                    self.verify(candidate, sig)

    def test_every_binding_rejects_even_when_signed_by_trusted_key(self):
        for key, value in self.policy.bindings().items():
            wrong = value + 1 if type(value) is int else value + "-other"
            with self.subTest(key=key):
                with self.assertRaises(EvidenceError):
                    self.verify(self.statement(**{key: wrong}))
        with self.assertRaises(EvidenceError):
            self.verify(self.statement(repository_id=True))

    def test_exact_field_set_and_parser(self):
        raw = self.statement()
        obj = json.loads(raw)
        del obj["run_attempt"]
        for candidate in (json.dumps(obj).encode(), raw[:-1] + b',"run_attempt":4}',
                          raw[:-1] + b',"passed":true}', b"[]", b"\xff", b"{" * 1001):
            with self.subTest(candidate=candidate[:80]):
                with self.assertRaises(EvidenceError):
                    self.verify(candidate)

    def test_freshness_boundaries(self):
        for value in ("2026-11-28T12:00:00Z", "2026-11-29T12:00:00Z"):
            self.assertEqual(self.verify(self.statement(issued_at=value)), "b" * 64)
        for value in ("2026-11-28T11:59:59Z", "2026-11-29T12:00:01Z",
                      "2026-11-31T12:00:00Z", "2026-11-29T12:00:00",
                      123):
            with self.subTest(value=value):
                with self.assertRaises(EvidenceError):
                    self.verify(self.statement(issued_at=value))

    def test_incoherent_policy_and_bounds(self):
        raw = self.statement()
        sig = self.sign(raw)
        for policy in (
            replace(self.policy, artifact=replace(self.policy.artifact, run_id=99)),
            replace(self.policy, job_name="unapproved"),
            replace(self.policy, producer_public_key=b"bad"),
            replace(self.policy, max_age=timedelta(hours=25)),
        ):
            with self.assertRaises(EvidenceError):
                self.verify(raw, sig, policy)
        with self.assertRaises(EvidenceError):
            self.verify(b"x" * (MAX_STATEMENT + 1), sig)

    def test_verifier_failure_is_closed(self):
        from unittest.mock import patch
        raw = self.statement()
        sig = self.sign(raw)
        with patch("tools.ci.release_artifact_provenance.subprocess.run",
                   side_effect=FileNotFoundError):
            with self.assertRaises(EvidenceError):
                self.verify(raw, sig)


    def test_composed_binding_checks_exact_job_and_archive(self):
        from unittest.mock import patch
        from tools.ci.release_artifact_provenance import (
            VerifiedArtifactBinding, retrieve_verified_binding,
        )
        policy = replace(self.policy, run=replace(
            self.policy.run, required=(("other", ("test",)), ("producer", ("test",)))))
        raw = self.statement()
        sig = self.sign(raw)
        with patch("tools.ci.github_run_evidence.retrieve", return_value=(8, 6)) as run, \
             patch("tools.ci.github_artifact_evidence.retrieve", return_value="b" * 64) as archive:
            self.assertEqual(retrieve_verified_binding(policy, raw, sig, "fixture", now=NOW),
                             VerifiedArtifactBinding(3, 4, 6, 5, "b" * 64))
            run.assert_called_once_with(policy.run, "fixture", now=NOW)
            archive.assert_called_once_with(policy.artifact, "fixture")

    def test_composed_binding_rejects_bad_signature_before_network(self):
        from unittest.mock import patch
        from tools.ci.release_artifact_provenance import retrieve_verified_binding
        raw = self.statement()
        with patch("tools.ci.github_run_evidence.retrieve") as run, \
             patch("tools.ci.github_artifact_evidence.retrieve") as archive:
            with self.assertRaises(EvidenceError):
                retrieve_verified_binding(self.policy, raw, self.sign(raw, key="other"),
                                          "fixture", now=NOW)
            run.assert_not_called()
            archive.assert_not_called()

    def test_composed_binding_rejects_job_substitution(self):
        from unittest.mock import patch
        from tools.ci.release_artifact_provenance import retrieve_verified_binding
        policy = replace(self.policy, run=replace(
            self.policy.run, required=(("other", ("test",)), ("producer", ("test",)))))
        raw = self.statement()
        sig = self.sign(raw)
        for job_ids in ((6, 8), (6,), (6, 6), (8, True), [8, 6]):
            with self.subTest(job_ids=job_ids):
                with patch("tools.ci.github_run_evidence.retrieve", return_value=job_ids), \
                     patch("tools.ci.github_artifact_evidence.retrieve") as archive:
                    with self.assertRaises(EvidenceError):
                        retrieve_verified_binding(policy, raw, sig, "fixture", now=NOW)
                    archive.assert_not_called()

    def test_composed_binding_rejects_unavailable_or_mismatched_evidence(self):
        from unittest.mock import patch
        from tools.ci.release_artifact_provenance import retrieve_verified_binding
        raw = self.statement()
        sig = self.sign(raw)
        with patch("tools.ci.github_run_evidence.retrieve", side_effect=EvidenceError("run failed")), \
             patch("tools.ci.github_artifact_evidence.retrieve") as archive:
            with self.assertRaises(EvidenceError):
                retrieve_verified_binding(self.policy, raw, sig, "fixture", now=NOW)
            archive.assert_not_called()
        with patch("tools.ci.github_run_evidence.retrieve", return_value=(6,)):
            with patch("tools.ci.github_artifact_evidence.retrieve", side_effect=EvidenceError("missing archive")):
                with self.assertRaises(EvidenceError):
                    retrieve_verified_binding(self.policy, raw, sig, "fixture", now=NOW)
            for digest in ("c" * 64, None):
                with patch("tools.ci.github_artifact_evidence.retrieve", return_value=digest):
                    with self.assertRaises(EvidenceError):
                        retrieve_verified_binding(self.policy, raw, sig, "fixture", now=NOW)


if __name__ == "__main__":
    unittest.main()
