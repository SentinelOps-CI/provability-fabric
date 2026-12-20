# SPDX-License-Identifier: Apache-2.0
"""Real filtered Rust binary, independent database reads and negative controls."""
import hashlib
import os
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from runtime.mediation.bound_snapshot import actuate, grant_for, identity, provision, run
from runtime.mediation.signed_protocol import SNAPSHOT_GRANT, SNAPSHOT_RECEIPT, public_key, sign, verify
from runtime.mediation.effect_protocol import decode


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        self.binary = Path(os.environ["PF_TEST_FILEREAD_BINARY"]).resolve(strict=True)
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.files = self.root / "files"
        self.files.mkdir()
        self.document = self.files / "allowed.txt"
        self.original = b"authorized immutable snapshot"
        self.document.write_bytes(self.original)
        self.sha = hashlib.sha256(self.original).hexdigest()
        self.grant, self.receipt = self.root / "grant.pem", self.root / "receipt.pem"
        for key in (self.grant, self.receipt):
            subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(key)],
                           check=True, capture_output=True, timeout=10)
        self.allowed = (("tenant", "alice", "document", self.sha),)
        self.authority = identity("test-deployment", public_key(self.grant), public_key(self.receipt), self.allowed)
        self.control, self.effect = self.root / "control.sqlite", self.root / "effect.sqlite"
        provision(self.control, self.authority, "coordinator")
        provision(self.effect, self.authority, "actuator")
        self.token = "test-token-" * 4
        self.principals = (("tenant", "alice", hashlib.sha256(self.token.encode()).digest()),)
        self.calls = 0

    def request(self, operation="read", **overrides):
        return dict(tenant="tenant", subject="alice", operation=operation,
                    resource="document", sha256=self.sha) | overrides

    def transport(self, grant):
        self.calls += 1
        return actuate(self.effect, self.authority, self.allowed, self.receipt,
                       {"document": "allowed.txt"}, self.binary, self.files, grant)

    def execute(self, request, token=None, transport=None):
        return run(self.control, self.authority, self.allowed, self.principals,
                   self.grant, self.token if token is None else token, request,
                   self.transport if transport is None else transport)

    def rows(self, path):
        db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
        try:
            return db.execute("SELECT grant,content,receipt FROM snapshots ORDER BY operation").fetchall()
        finally:
            db.close()

    def test_actual_snapshot_and_exact_replay(self):
        self.assertEqual(self.execute(self.request()), self.original)
        self.document.write_bytes(b"changed after commit")
        self.assertEqual(self.execute(self.request()), self.original)
        self.assertEqual(self.calls, 1)
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        grant, content, receipt = self.rows(self.effect)[0]
        self.assertEqual(content, self.original)
        observed = verify(public_key(self.receipt), SNAPSHOT_RECEIPT, decode(receipt))
        self.assertEqual(observed["sha256"], self.sha)
        self.assertEqual(observed["size"], len(self.original))

    def test_denial_before_dispatch(self):
        for req, token in ((self.request(subject="bob"), None),
                           (self.request(tenant="other"), None),
                           (self.request(resource="other"), None),
                           (self.request(sha256="0"*64), None),
                           (self.request(), "wrong-token-"*4)):
            with self.assertRaises(PermissionError):
                self.execute(req, token=token)
        self.assertEqual(self.calls, 0)
        self.assertEqual(self.rows(self.control), [])
        self.assertEqual(self.rows(self.effect), [])

    def test_actual_adapter_refuses_changed_file(self):
        self.document.write_bytes(b"wrong bytes before execution")
        with self.assertRaisesRegex(ValueError, "adapter refused"):
            self.execute(self.request())
        self.assertEqual(len(self.rows(self.effect)), 1)
        self.assertIsNone(self.rows(self.effect)[0][1])
        self.assertIsNone(self.rows(self.control)[0][1])
        self.document.write_bytes(self.original)
        with patch("runtime.mediation.bound_snapshot._read_snapshot") as read:
            with self.assertRaisesRegex(ValueError, "ambiguous actuator reservation"):
                self.execute(self.request())
            read.assert_not_called()
        # A separately authorized operation is the only way to request a new read.
        self.assertEqual(self.execute(self.request("new-operation")), self.original)

    @unittest.skipUnless(hasattr(os, "fork"), "Linux abrupt-process fixture")
    def test_abrupt_exit_after_actual_adapter_read_never_retries(self):
        from runtime.mediation import bound_snapshot
        request = self.request("crash-after-read")
        envelope = sign(self.grant, SNAPSHOT_GRANT, grant_for(self.authority, request))
        original_read = bound_snapshot._read_snapshot

        def crash_after_read(*args):
            content = original_read(*args)
            # Distinguish a real successful read from a setup/adapter failure.
            os._exit(73 if content == self.original else 74)

        pid = os.fork()
        if pid == 0:
            try:
                with patch("runtime.mediation.bound_snapshot._read_snapshot", side_effect=crash_after_read):
                    self.transport(envelope)
            except BaseException:
                os._exit(75)
            os._exit(76)
        _, status = os.waitpid(pid, 0)
        self.assertTrue(os.WIFEXITED(status))
        self.assertEqual(os.WEXITSTATUS(status), 73)
        rows = self.rows(self.effect)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0][1:], (None, None))
        with patch("runtime.mediation.bound_snapshot._read_snapshot") as read:
            with self.assertRaisesRegex(ValueError, "ambiguous actuator reservation"):
                self.transport(envelope)
            read.assert_not_called()
        self.assertEqual(self.rows(self.effect), rows)

    def test_lost_ack_recovers_committed_bytes_without_reread(self):
        def lose(grant):
            self.transport(grant)
            raise OSError("lost acknowledgment")
        with self.assertRaises(OSError):
            self.execute(self.request(), transport=lose)
        self.assertIsNone(self.rows(self.control)[0][1])
        self.assertEqual(self.rows(self.effect)[0][1], self.original)
        self.document.unlink()
        self.assertEqual(self.execute(self.request()), self.original)
        self.assertEqual(self.rows(self.control), self.rows(self.effect))

    def test_mutated_response_and_signed_out_of_scope_grant(self):
        def mutate(grant):
            content, receipt = self.transport(grant)
            return content + b"x", receipt
        with self.assertRaisesRegex(ValueError, "snapshot bytes mismatch"):
            self.execute(self.request(), transport=mutate)
        self.assertIsNone(self.rows(self.control)[0][1])
        unauthorized = sign(self.grant, SNAPSHOT_GRANT,
                            grant_for(self.authority, self.request("bad", subject="bob")))
        with self.assertRaises(PermissionError):
            self.transport(unauthorized)
        self.assertEqual(len(self.rows(self.effect)), 1)
        self.assertEqual(self.execute(self.request()), self.original)

    def test_missing_store_refuses_recreation(self):
        self.effect.unlink()
        with self.assertRaises(sqlite3.OperationalError):
            self.execute(self.request())
        self.assertFalse(self.effect.exists())
        self.assertIsNone(self.rows(self.control)[0][1])


if __name__ == "__main__":
    unittest.main()
