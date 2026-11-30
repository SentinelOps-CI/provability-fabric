# SPDX-License-Identifier: Apache-2.0
"""Authenticate a release-bound artifact statement, not execution or approval.

The operator supplies the producer public key and every expected binding.
The candidate supplies only the exact signed JSON bytes and detached signature.
The trusted OpenSSL executable and verifier environment are part of the TCB.
"""
from dataclasses import dataclass
from datetime import datetime, timedelta
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from tools.ci.github_artifact_evidence import ArtifactPolicy
from tools.ci.github_run_evidence import EvidenceError, Policy, _check, _json_object

DOMAIN = b"PF-RELEASE-ARTIFACT-PROVENANCE-V1\x00"
# RFC 8410 SubjectPublicKeyInfo for an Ed25519 raw 32-byte public key.
ED25519_SPKI_PREFIX = bytes.fromhex("302a300506032b6570032100")
MAX_STATEMENT = 16 * 1024


@dataclass(frozen=True)
class ProvenancePolicy:
    run: Policy
    artifact: ArtifactPolicy
    release_tag: str
    policy_sha256: str
    producer_id: str
    producer_public_key: bytes
    job_id: int
    job_name: str
    max_age: timedelta = timedelta(hours=24)

    def bindings(self):
        self.run.validate()
        self.artifact.validate()
        r, a = self.run, self.artifact
        _check((r.repository, r.repository_id, r.run_id, r.branch, r.commit) ==
               (a.repository, a.repository_id, a.run_id, a.branch, a.commit),
               "incoherent artifact and run policies")
        _check(isinstance(self.release_tag, str) and
               re.fullmatch(r"v[A-Za-z0-9._-]{1,127}", self.release_tag),
               "invalid release tag")
        _check(isinstance(self.policy_sha256, str) and
               re.fullmatch(r"[0-9a-f]{64}", self.policy_sha256), "invalid policy digest")
        _check(isinstance(self.producer_id, str) and
               re.fullmatch(r"[A-Za-z0-9_.:/-]{1,128}", self.producer_id),
               "invalid producer identity")
        _check(type(self.producer_public_key) is bytes and
               len(self.producer_public_key) == 32, "invalid producer key")
        _check(type(self.job_id) is int and self.job_id > 0 and
               self.job_name in {name for name, _ in r.required}, "invalid producer job")
        _check(isinstance(self.max_age, timedelta) and
               timedelta(0) < self.max_age <= r.max_age, "invalid freshness policy")
        return {
            "contract": "pf-release-artifact-provenance-v1",
            "repository": r.repository,
            "repository_id": r.repository_id,
            "workflow_id": r.workflow_id,
            "workflow_path": r.workflow_path,
            "source_branch": r.branch,
            "source_commit": r.commit,
            "release_tag": self.release_tag,
            "policy_sha256": self.policy_sha256,
            "run_id": r.run_id,
            "run_attempt": r.attempt,
            "job_id": self.job_id,
            "job_name": self.job_name,
            "artifact_id": a.artifact_id,
            "artifact_name": a.name,
            "artifact_sha256": a.sha256,
            "producer_id": self.producer_id,
        }


def _verify_ed25519(public_key, statement, signature):
    """No caller-provided executable, algorithm, flags, path, or key selection."""
    try:
        with TemporaryDirectory(prefix="pf-provenance-") as directory:
            root = Path(directory)
            (root / "key.der").write_bytes(ED25519_SPKI_PREFIX + public_key)
            (root / "statement").write_bytes(DOMAIN + statement)
            (root / "signature").write_bytes(signature)
            result = subprocess.run(
                ["openssl", "pkeyutl", "-verify", "-pubin", "-keyform", "DER",
                 "-inkey", str(root / "key.der"), "-rawin",
                 "-in", str(root / "statement"), "-sigfile", str(root / "signature")],
                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL, timeout=10, check=False,
            )
            _check(result.returncode == 0, "producer signature rejected")
    except (OSError, subprocess.TimeoutExpired):
        raise EvidenceError("producer signature verifier unavailable") from None


def verify_statement(policy, statement, signature, *, now):
    """Return exact authenticated artifact digest, never a release verdict."""
    expected = policy.bindings()
    _check(type(statement) is bytes and 0 < len(statement) <= MAX_STATEMENT,
           "invalid statement size or type")
    _check(type(signature) is bytes and len(signature) == 64, "invalid signature size")
    _check(isinstance(now, datetime) and now.utcoffset() is not None, "invalid clock")
    _verify_ed25519(policy.producer_public_key, statement, signature)
    try:
        obj = json.loads(statement.decode("utf-8"), object_pairs_hook=_json_object)
    except (UnicodeError, json.JSONDecodeError, RecursionError):
        raise EvidenceError("invalid signed JSON") from None
    _check(type(obj) is dict and set(obj) == set(expected) | {"issued_at"},
           "invalid signed field set")
    for key, value in expected.items():
        _check(type(obj[key]) is type(value) and obj[key] == value,
               "signed binding mismatch: " + key)
    issued = obj["issued_at"]
    _check(isinstance(issued, str) and
           re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", issued),
           "invalid signed timestamp")
    try:
        timestamp = datetime.fromisoformat(issued.replace("Z", "+00:00"))
    except ValueError:
        raise EvidenceError("invalid signed timestamp") from None
    _check(timedelta(0) <= now - timestamp <= policy.max_age, "stale or future statement")
    return obj["artifact_sha256"]
