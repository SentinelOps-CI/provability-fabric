# SPDX-License-Identifier: Apache-2.0
"""Disposable TLS/TCP PostgreSQL evidence service qualification."""
import os
from pathlib import Path
import secrets
import sqlite3
import subprocess
import sys
import time
import unittest

# The general test collector does not provision this disposable PostgreSQL
# fixture. Its dedicated native workflow explicitly enables it and fails if
# the driver or database is missing.
ENABLED = os.environ.get("PF_SNAPSHOT_LEDGER_DISPOSABLE") == "1"
if ENABLED:
    import psycopg2
    from psycopg2 import sql
    from runtime.mediation.snapshot_ledger import SCHEMA, connect
from test_snapshot_role_isolation import SnapshotFixture, FileAccessObserver, COORD, ACT, OUTSIDER
from test_snapshot_live_monitor import LiveMonitorFixture
from runtime.mediation.snapshot_monitor_protocol import verify_observation
from runtime.mediation.bound_snapshot import grant_for
from runtime.mediation.effect_protocol import canonical, decode, digest
from runtime.mediation.signed_protocol import public_key, sign, SNAPSHOT_GRANT, SNAPSHOT_RECEIPT, SNAPSHOT_OBSERVATION
from runtime.mediation.snapshot_ledger_protocol import verify_ack
from runtime.mediation.snapshot_ledger_transport import exchange

LEDGER = 65533


class RemoteLedgerFixture:
    def additional_authority(self):
        self.ldir = self.root / "ledger"
        self.ldir.mkdir(mode=0o700)
        self.ledger_private = self.ldir / "signer.pem"
        self.tls_key = self.ldir / "tls.pem"
        self.cert = self.root / "ledger-ca.pem"
        subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(self.ledger_private)],
                       check=True, capture_output=True, timeout=10)
        subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1",
                        "-subj", "/CN=127.0.0.1", "-addext", "subjectAltName=IP:127.0.0.1",
                        "-keyout", str(self.tls_key), "-out", str(self.cert)],
                       check=True, capture_output=True, timeout=15)
        self.cert.chmod(0o444)
        return super().additional_authority() | {"ledger_public": public_key(self.ledger_private)}

    def additional_coordinator_config(self):
        self.assertEqual(os.environ.get("PF_SNAPSHOT_LEDGER_DISPOSABLE"), "1")
        self.owner_dsn = os.environ["PF_SNAPSHOT_LEDGER_OWNER_DSN"]
        params = psycopg2.extensions.parse_dsn(self.owner_dsn)
        self.assertEqual(params["host"], "127.0.0.1")
        self.assertEqual(params["dbname"], "pf_snapshot_fixture")
        self.role = "pf_snap_" + secrets.token_hex(8)
        password = secrets.token_hex(24)
        db = connect(self.owner_dsn)
        try:
            with db:
                with db.cursor() as cur:
                    cur.execute("SELECT current_database()")
                    self.assertEqual(cur.fetchone(), ("pf_snapshot_fixture",))
                    cur.execute(SCHEMA)
                    cur.execute("INSERT INTO pf_snapshot_ledger.identity VALUES(true,%s)",
                                (canonical(self.authority),))
                    cur.execute(sql.SQL("CREATE ROLE {} LOGIN NOSUPERUSER NOBYPASSRLS NOCREATEDB NOCREATEROLE NOINHERIT PASSWORD %s").format(sql.Identifier(self.role)), (password,))
                    for grant in ("GRANT USAGE ON SCHEMA pf_snapshot_ledger TO {}",
                                  "GRANT SELECT ON pf_snapshot_ledger.identity TO {}",
                                  "GRANT SELECT, INSERT ON pf_snapshot_ledger.entries TO {}"):
                        cur.execute(sql.SQL(grant).format(sql.Identifier(self.role)))
        finally:
            db.close()
        self.addCleanup(self.cleanup_db)
        params.update(user=self.role, password=password)
        self.dsn = psycopg2.extensions.make_dsn(**params)
        self.lcfg = self.ldir / "config.json"
        self.ready = self.ldir / "ready"
        self.lcfg.write_bytes(canonical({
            "authority": self.authority, "allowed": self.allowed, "policy": self.policy,
            "ledger_private": str(self.ledger_private), "dsn": self.dsn,
            "tls_cert": str(self.cert), "tls_key": str(self.tls_key), "ready": str(self.ready),
            "monitor_config": self.config if "monitor_public" in self.authority else None,
        }))
        for path in self.ldir.iterdir():
            os.chown(path, LEDGER, LEDGER)
            path.chmod(0o600)
        os.chown(self.ldir, LEDGER, LEDGER)
        self.ledger_process = None
        self.addCleanup(self.stop_ledger)
        self.start_ledger()
        return super().additional_coordinator_config() | {"ledger_port": self.port, "ledger_ca": str(self.cert)}

    def cleanup_db(self):
        db = connect(self.owner_dsn)
        try:
            with db:
                with db.cursor() as cur:
                    cur.execute("DROP SCHEMA pf_snapshot_ledger CASCADE")
                    cur.execute(sql.SQL("DROP ROLE {}").format(sql.Identifier(self.role)))
        finally:
            db.close()

    def start_ledger(self):
        self.ready.unlink(missing_ok=True)
        self.ledger_process = subprocess.Popen(
            [sys.executable, "-m", "runtime.mediation.snapshot_ledger", str(self.lcfg)],
            cwd=self.root, env={"PATH": "/usr/bin:/bin", "PYTHONPATH": str(self.root),
                                "PYTHONDONTWRITEBYTECODE": "1"},
            user=LEDGER, group=LEDGER, extra_groups=[], umask=0o077,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(100):
            self.assertIsNone(self.ledger_process.poll(), "ledger startup refused")
            if self.ready.exists():
                raw = self.ready.read_text()
                if raw.isdigit():
                    self.port = int(raw)
                    return
            time.sleep(0.05)
        self.fail("ledger startup timeout")

    def stop_ledger(self):
        if self.ledger_process is not None and self.ledger_process.poll() is None:
            self.ledger_process.terminate()
            try:
                self.ledger_process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.ledger_process.kill()
                self.ledger_process.wait(timeout=5)

    def restart_ledger(self):
        self.stop_ledger()
        self.start_ledger()
        cfg = decode(self.ccfg.read_bytes())
        cfg["ledger_port"] = self.port
        self.ccfg.write_bytes(canonical(cfg))

    def persisted(self):
        db = connect(self.owner_dsn)
        try:
            with db.cursor() as cur:
                cur.execute("""SELECT tenant,operation,grant_envelope,receipt_envelope,cost
                    FROM pf_snapshot_ledger.entries ORDER BY tenant,operation""")
                return [(t,o,decode(bytes(g)),decode(bytes(r)),c) for t,o,g,r,c in cur.fetchall()]
        finally:
            db.close()

    def persisted_observations(self):
        db = connect(self.owner_dsn)
        try:
            with db.cursor() as cur:
                cur.execute("SELECT tenant,operation,coordinator_observation FROM pf_snapshot_ledger.entries")
                return {(t,o):decode(bytes(value)) for t,o,value in cur.fetchall()}
        finally:
            db.close()

    def local_acks(self):
        db = sqlite3.connect(self.control.as_uri() + "?mode=ro", uri=True)
        try:
            return {operation: decode(ack) for operation,ack in
                    db.execute("SELECT operation,acknowledgment FROM ledger_acks")}
        finally:
            db.close()

@unittest.skipUnless(ENABLED, "dedicated disposable PostgreSQL qualification required")
class RemoteLedgerTests(RemoteLedgerFixture, SnapshotFixture, unittest.TestCase):
    def test_network_commitment_boundary(self):
        code = "import os,sys; assert all(not os.access(p,os.R_OK) and not os.access(p,os.W_OK) for p in sys.argv[1:])"
        for uid in (COORD, ACT, OUTSIDER):
            result = self.as_user(uid, ["-c", code, *map(str,(self.ledger_private,self.tls_key,self.lcfg))])
            self.assertEqual(result.returncode, 0, result.stderr[:1000])
        result = self.as_user(LEDGER, ["-c", code, *map(str,(self.grant,self.receipt,self.control,self.effect,self.document))])
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        observer = FileAccessObserver({"document": self.document})
        self.addCleanup(observer.close)
        with self.document.open("rb") as stream:
            self.assertEqual(stream.read(1), self.original[:1])
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.stop_ledger()
        first = self.request("remote-first")
        result = self.execute(first)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.rows(self.effect)), 1)
        self.assertIsNone(self.rows(self.control)[0][1])
        self.assertEqual(self.persisted(), [])
        self.assertEqual(self.local_acks(), {})
        self.restart_ledger()
        result = self.execute(first, drop_ledger_ack=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.persisted()), 1)
        self.assertEqual(self.local_acks(), {})
        self.assertIsNone(self.rows(self.control)[0][1])
        self.restart_ledger()
        result = self.execute(first, mutate_ledger_ack=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.persisted()), 1)
        self.assertEqual(self.local_acks(), {})
        result = self.execute(first)
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(observer.drain(), {})
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        tenant, operation, grant, receipt, cost = self.persisted()[0]
        self.assertEqual((tenant,operation,cost), ("tenant","remote-first",2))
        self.assertEqual(grant["payload"], grant_for(self.authority, first))
        self.assertEqual(receipt, decode(self.rows(self.effect)[0][2]))
        verify_ack(self.authority, grant["payload"], receipt, cost, self.local_acks()[operation])
        second = self.request("remote-second")
        new_grant = sign(self.grant, SNAPSHOT_GRANT, grant_for(self.authority, second))
        with self.assertRaises((OSError, ValueError)):
            exchange(self.port, self.cert, new_grant, receipt)
        ack = exchange(self.port, self.cert, grant, receipt)
        verify_ack(self.authority, grant["payload"], receipt, cost, ack)
        with self.assertRaises((OSError, ValueError)):
            exchange(self.port, self.cert, grant, dict(receipt, signature="0"*128))
        conflicting = sign(self.receipt, SNAPSHOT_RECEIPT, dict(receipt["payload"], size=0))
        with self.assertRaises((OSError, ValueError)):
            exchange(self.port, self.cert, grant, conflicting)
        self.assertEqual(len(self.persisted()), 1)
        result = self.execute(second)
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.persisted()), 2)
        self.assertEqual(len(self.local_acks()), 2)
        # Fill the remaining account budget through real adapter commitments.
        for operation in ("remote-third", "remote-fourth"):
            result = self.execute(self.request(operation))
            self.assertEqual(result.returncode, 0, result.stderr[:1000])
            self.assertEqual(result.stdout, self.original)
            self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.persisted()), 4)
        self.assertEqual(sum(row[4] for row in self.persisted()), 8)
        # Privileged fixture signs a hypothetical pair solely as a negative
        # control for ledger-local enforcement. It is NOT an observed effect.
        def signed_pair(request):
            grant = grant_for(self.authority, request)
            return (sign(self.grant, SNAPSHOT_GRANT, grant),
                    sign(self.receipt, SNAPSHOT_RECEIPT,
                         {"grant_digest": digest(grant), "sha256": request["sha256"],
                          "size": len(self.original), "status": "snapshot_committed"}))
        for request in (self.request("remote-over-budget"), self.request("remote-spam", resource="spam"),
                        self.request("remote-drift", resource="drift"), self.request("remote-wrong", subject="bob")):
            with self.assertRaises((OSError, ValueError)):
                exchange(self.port, self.cert, *signed_pair(request))
        with self.assertRaises((OSError, ValueError)):
            exchange(self.port, "/etc/ssl/certs/ca-certificates.crt", grant, receipt)
        self.assertEqual(len(self.persisted()), 4)
        self.assertEqual(observer.drain(), {})
        # Independent account, real effect and distinct signed tenant.
        other = self.execute(self.request("remote-other", tenant="other-tenant"), token=self.other_token)
        self.assertEqual(other.returncode, 0, other.stderr[:1000])
        self.assertEqual(other.stdout, self.original)
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.persisted()), 5)
        self.assertEqual(len(self.local_acks()), 5)
        self.assertEqual(sum(row[4] for row in self.persisted() if row[0] == "other-tenant"), 2)
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        db = connect(self.dsn)
        try:
            for statement in ("DELETE FROM pf_snapshot_ledger.entries",
                              "UPDATE pf_snapshot_ledger.entries SET cost=1",
                              "TRUNCATE pf_snapshot_ledger.entries",
                              "INSERT INTO pf_snapshot_ledger.identity VALUES(true,'x'::bytea)"):
                with self.assertRaises(psycopg2.errors.InsufficientPrivilege):
                    with db:
                        with db.cursor() as cur:
                            cur.execute(statement)
        finally:
            db.close()
        self.assertEqual(len(self.persisted()), 5)
        self.stop_ledger()
        self.assertEqual(self.execute(first).stdout, self.original)
        self.assertEqual(observer.drain(), {})
        db = sqlite3.connect(self.control)
        try:
            with db:
                db.execute("DELETE FROM ledger_acks WHERE operation=?", ("remote-first",))
        finally:
            db.close()
        result = self.execute(first)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.persisted()), 5)
        print("PASS: actual PostgreSQL commitment, lost/forged acknowledgment, exact replay, pair conflict, restricted role and missing local acknowledgment")


@unittest.skipUnless(ENABLED, "dedicated disposable PostgreSQL qualification required")
class ComposedLedgerMonitorTests(RemoteLedgerFixture, LiveMonitorFixture, SnapshotFixture, unittest.TestCase):
    def test_composed_admission_effect_and_ledger_recovery(self):
        observer = FileAccessObserver({"document": self.document})
        self.addCleanup(observer.close)
        with self.document.open("rb") as stream:
            self.assertEqual(stream.read(1), self.original[:1])
        self.assertEqual(observer.drain()["document"] & 33, 33)
        keys = [self.authority[k] for k in ("grant_public", "receipt_public", "ledger_public", "monitor_public")]
        self.assertEqual(len(set(keys)), 4)
        self.set_state(healthy=False)
        request = self.request("composed-first")
        for result in (self.execute(request), self.direct_grant(request)):
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain(), {})
        self.assertEqual(self.rows(self.control), [])
        self.assertEqual(self.rows(self.effect), [])
        self.assertEqual(self.admissions(), [])
        self.assertEqual(self.persisted(), [])
        self.set_state()
        self.stop_ledger()
        result = self.execute(request)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.rows(self.effect)), 1)
        self.assertIsNone(self.rows(self.control)[0][1])
        self.assertEqual(len(self.admissions()), 1)
        self.assertEqual(self.persisted(), [])
        self.assertEqual(self.local_acks(), {})
        grant = grant_for(self.authority, request)
        key = ("tenant", "composed-first")
        for role, store in (("coordinator", self.control), ("actuator", self.effect)):
            verify_observation(self.authority, grant, role, self.observations(store)[key])
        self.stop_monitor()
        self.set_state(healthy=False)
        self.restart_ledger()
        co = self.observations(self.control)[key]
        ac = self.observations(self.effect)[key]
        envelope = sign(self.grant, SNAPSHOT_GRANT, grant)
        receipt = decode(self.rows(self.effect)[0][2])
        self.assertEqual(receipt["payload"]["actuator_observation"], ac)
        # These are deliberately invalid evidence submissions, not effects.
        # Even a valid actuator signature cannot replace independent monitor evidence.
        missing = dict(receipt["payload"])
        del missing["actuator_observation"]
        swapped = dict(receipt["payload"], actuator_observation=co)
        forged = dict(ac, signature="0"*128)
        wrong_epoch = sign(self.mkey, SNAPSHOT_OBSERVATION, dict(ac["payload"], epoch="wrong"))
        wrong_limit = sign(self.mkey, SNAPSHOT_OBSERVATION, dict(ac["payload"], limit=128))
        wrong_grant = sign(self.mkey, SNAPSHOT_OBSERVATION, dict(ac["payload"], grant_digest="0"*64))
        same_nonce = sign(self.mkey, SNAPSHOT_OBSERVATION, dict(ac["payload"], nonce=co["payload"]["nonce"]))
        for invalid in (missing, swapped, *(dict(receipt["payload"], actuator_observation=o)
                         for o in (forged,wrong_epoch,wrong_limit,wrong_grant,same_nonce))):
            with self.assertRaises((OSError, ValueError)):
                exchange(self.port, self.cert, envelope, sign(self.receipt, SNAPSHOT_RECEIPT, invalid), co)
        for invalid_co in (None, ac, dict(co, signature="0"*128)):
            with self.assertRaises((OSError, ValueError)):
                exchange(self.port,self.cert,envelope,receipt,invalid_co)
        self.assertEqual(self.persisted(), [])
        self.assertEqual(observer.drain(), {})
        result = self.execute(request, drop_ledger_ack=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.persisted()), 1)
        self.assertEqual(self.local_acks(), {})
        self.assertIsNone(self.rows(self.control)[0][1])
        result = self.execute(request)
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.persisted()), 1)
        self.assertEqual(len(self.admissions()), 1)
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        tenant, operation, envelope, receipt, cost = self.persisted()[0]
        self.assertEqual((tenant, operation, cost), ("tenant", "composed-first", 2))
        self.assertEqual(envelope["payload"], grant)
        self.assertEqual(receipt, decode(self.rows(self.effect)[0][2]))
        ack = self.local_acks()[operation]
        verify_ack(self.authority, grant, receipt, cost, ack, observation=co)
        self.assertEqual(self.persisted_observations(), {key:co})
        self.assertEqual(ack["payload"]["coordinator_observation_digest"], digest(co))
        # An alternate valid monitor envelope for this same grant conflicts
        # with the exact previously committed coordinator observation.
        alt = sign(self.mkey, SNAPSHOT_OBSERVATION, dict(co["payload"], nonce="f"*64))
        with self.assertRaises((OSError, ValueError)):
            exchange(self.port,self.cert,envelope,receipt,alt)
        self.assertEqual(self.persisted_observations(), {key:co})
        exact = exchange(self.port,self.cert,envelope,receipt,co)
        verify_ack(self.authority,grant,receipt,cost,exact,observation=co)
        self.stop_ledger()
        result = self.execute(request)
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(observer.drain(), {})
        result = self.execute(self.request("composed-new"))
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.rows(self.control)), 1)
        self.assertEqual(len(self.rows(self.effect)), 1)
        self.assertEqual(len(self.admissions()), 1)
        self.assertEqual(len(self.persisted()), 1)
        print("PASS: composed monitor admission, actual inode access, durable PostgreSQL commitment and historical recovery")


if __name__ == "__main__":
    unittest.main()
