# SPDX-License-Identifier: Apache-2.0
"""Disposable Linux qualification of independently measured snapshot admission."""
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import time
import unittest

from test_snapshot_role_isolation import SnapshotFixture, FileAccessObserver, COORD, ACT, OUTSIDER
from runtime.mediation.bound_snapshot import grant_for
from runtime.mediation.effect_protocol import canonical, decode, digest
from runtime.mediation.signed_protocol import public_key, sign, SNAPSHOT_GRANT
from runtime.mediation.snapshot_monitor import admit, provision, exchange
from runtime.mediation.snapshot_monitor_protocol import obtain, verify_observation

MONITOR = 65534
ENABLED = os.environ.get("PF_SNAPSHOT_MONITOR_DISPOSABLE") == "1"


class LiveMonitorFixture:
    def additional_authority(self):
        self.mdir = self.root / "monitor"
        self.mdir.mkdir(mode=0o700)
        self.msdir = self.root / "monitor-socket"
        self.msdir.mkdir(mode=0o755)
        os.chown(self.msdir, MONITOR, MONITOR)
        self.msock = self.msdir / "monitor.sock"
        self.mkey = self.mdir / "signer.pem"
        subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(self.mkey)],
                       check=True, capture_output=True, timeout=10)
        self.state = self.root / "assumption.json"
        self.config = {"epoch": "live-epoch-1", "max_age_seconds": 60,
                       "window_seconds": 3600, "limit": 2}
        self.set_state()
        return super().additional_authority() | {"monitor_public": public_key(self.mkey),
                "monitor_config_digest": digest(self.config)}

    def set_state(self, **changes):
        value = {"epoch": self.config["epoch"], "healthy": True,
                 "observed_at": int(time.time())} | changes
        temp = self.root / "assumption-next.json"
        with temp.open("xb") as stream:
            stream.write(canonical(value))
        os.chown(temp, 0, MONITOR)
        temp.chmod(0o440)
        os.replace(temp, self.state)

    def additional_coordinator_config(self):
        self.mstore = self.mdir / "admissions.sqlite"
        provision(self.mstore, self.authority)
        self.mcfg = self.mdir / "config.json"
        self.mcfg.write_bytes(canonical({
            "authority": self.authority, "allowed": self.allowed, "policy": self.policy,
            "monitor_config": self.config, "socket": str(self.msock),
            "private": str(self.mkey), "state": str(self.state), "store": str(self.mstore),
            "coordinator_uid": COORD, "actuator_uid": ACT,
        }))
        for p in self.mdir.iterdir():
            os.chown(p, MONITOR, MONITOR)
            p.chmod(0o600)
        os.chown(self.mdir, MONITOR, MONITOR)
        self.monitor = None
        self.addCleanup(self.stop_monitor)
        self.start_monitor()
        return super().additional_coordinator_config() | {"monitor_socket": str(self.msock), "monitor_uid": MONITOR}

    def additional_actuator_config(self):
        return super().additional_actuator_config() | {"monitor_socket": str(self.msock), "monitor_uid": MONITOR}

    def start_monitor(self):
        # Only this trusted fixture removes its own stopped server's socket.
        self.msock.unlink(missing_ok=True)
        self.monitor = subprocess.Popen(
            [sys.executable, "-m", "runtime.mediation.snapshot_monitor", str(self.mcfg)],
            cwd=self.root, env={"PATH": "/usr/bin:/bin", "PYTHONPATH": str(self.root),
                                "PYTHONDONTWRITEBYTECODE": "1"},
            user=MONITOR, group=MONITOR, extra_groups=[], umask=0o077,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(100):
            self.assertIsNone(self.monitor.poll(), "monitor startup refused")
            if self.msock.exists():
                return
            time.sleep(0.05)
        self.fail("monitor startup timeout")

    def stop_monitor(self):
        if self.monitor is not None and self.monitor.poll() is None:
            self.monitor.terminate()
            try:
                self.monitor.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.monitor.kill()
                self.monitor.wait(timeout=5)

    def observations(self, path):
        db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
        try:
            return {(tenant, operation): decode(obs) for tenant,operation,obs in
                    db.execute("SELECT tenant,operation,observation FROM monitor_observations")}
        finally:
            db.close()

    def admissions(self):
        db = sqlite3.connect(self.mstore.as_uri() + "?mode=ro", uri=True)
        try:
            return db.execute("SELECT tenant,operation,grant_digest FROM admissions ORDER BY tenant,operation").fetchall()
        finally:
            db.close()

@unittest.skipUnless(ENABLED, "dedicated disposable Linux monitor fixture required")
class LiveMonitorTests(LiveMonitorFixture, SnapshotFixture, unittest.TestCase):
    def test_fresh_state_rate_and_historical_recovery(self):
        code = "import os,sys; assert all(not os.access(p,os.R_OK) and not os.access(p,os.W_OK) for p in sys.argv[1:])"
        for uid in (COORD, ACT, OUTSIDER):
            r = self.as_user(uid, ["-c", code, *map(str,(self.mkey,self.mstore,self.mcfg,self.state))])
            self.assertEqual(r.returncode, 0, r.stderr[:1000])
        r = self.as_user(MONITOR, ["-c", code, *map(str,(self.grant,self.receipt,self.control,self.effect,self.document))])
        self.assertEqual(r.returncode, 0, r.stderr[:1000])
        observer = FileAccessObserver({"document": self.document})
        self.addCleanup(observer.close)
        with self.document.open("rb") as stream:
            self.assertEqual(stream.read(1), self.original[:1])
        self.assertEqual(observer.drain()["document"] & 33, 33)

        def deny(request, direct=False):
            before = self.rows(self.effect)
            r = self.direct_grant(request) if direct else self.execute(request)
            self.assertNotEqual(r.returncode, 0)
            self.assertEqual(r.stdout, b"")
            self.assertEqual(observer.drain(), {})
            self.assertEqual(self.rows(self.effect), before)

        # Independently provisioned source faults, not client risk fields.
        for label, changes in (("stale", {"observed_at": int(time.time())-120}),
                               ("epoch", {"epoch": "wrong-epoch"}),
                               ("unhealthy", {"healthy": False}),
                               ("future", {"observed_at": int(time.time())+120})):
            self.set_state(**changes)
            deny(self.request(label))
            deny(self.request(label+"-direct"), direct=True)
            self.assertEqual(self.rows(self.control), [])
            self.assertEqual(self.admissions(), [])
        self.state.unlink()
        deny(self.request("absent"))
        self.assertEqual(self.admissions(), [])
        self.set_state()
        first = self.request("live-first")
        r = self.execute(first)
        self.assertEqual(r.returncode, 0, r.stderr[:1000])
        self.assertEqual(r.stdout, self.original)
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.admissions()), 1)
        grant = grant_for(self.authority, first)
        co = self.observations(self.control)[("tenant","live-first")]
        ac = self.observations(self.effect)[("tenant","live-first")]
        for role, observation in (("coordinator",co),("actuator",ac)):
            verify_observation(self.authority, grant, role, observation)
            self.assertEqual(observation["payload"]["admitted_count"], 1)
        self.assertNotEqual(co["payload"]["nonce"], ac["payload"]["nonce"])
        # Fresh challenge and role binding independently reject replay.
        env = sign(self.grant, SNAPSHOT_GRANT, grant)
        with self.assertRaises((OSError,ValueError)):
            obtain(self.authority, grant, env, "coordinator", lambda _g,_n: co)
        with self.assertRaises((OSError,ValueError)):
            verify_observation(self.authority, grant, "actuator", co)
        # Outsider holds a valid signed grant but is not an admitted peer.
        probe = ("import sys; from runtime.mediation.effect_protocol import decode; "
                 "from runtime.mediation.snapshot_monitor import exchange; "
                 "exchange(sys.argv[1],int(sys.argv[2]),decode(sys.stdin.buffer.read()),'a'*64)")
        r = self.as_user(OUTSIDER, ["-c",probe,str(self.msock),str(MONITOR)], canonical(env))
        self.assertNotEqual(r.returncode, 0)
        self.assertEqual(len(self.admissions()), 1)

        # A validly signed actuator request still requires current state.
        self.set_state(healthy=False)
        deny(self.request("drift-direct"), direct=True)
        self.assertEqual(len(self.admissions()), 1)
        self.set_state()
        second = self.request("live-second")
        r = self.execute(second, drop=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertEqual(r.stdout, b"")
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.admissions()), 2)
        self.assertEqual(len(self.rows(self.effect)), 2)

        # Restarting the independent authority does not reset the window.
        self.stop_monitor()
        self.start_monitor()
        self.set_state()
        deny(self.request("over-rate"))
        deny(self.request("over-rate-direct"), direct=True)
        self.assertEqual(len(self.admissions()), 2)
        self.assertEqual(sum(row[2] for row in self.charges(self.effect)), 4)
        self.assertEqual(len(self.rows(self.control)), 2)
        other = self.request("live-other", tenant="other-tenant")
        r = self.execute(other, token=self.other_token)
        self.assertEqual(r.returncode, 0, r.stderr[:1000])
        self.assertEqual(r.stdout, self.original)
        self.assertEqual(observer.drain()["document"] & 33, 33)
        self.assertEqual(len(self.admissions()), 3)

        # Recovery of an already committed effect is historical, not a new
        # admission. The monitor can be absent; no reread or new rate charge.
        self.stop_monitor()
        self.set_state(healthy=False)
        r = self.execute(second)
        self.assertEqual(r.returncode, 0, r.stderr[:1000])
        self.assertEqual(r.stdout, self.original)
        self.assertEqual(observer.drain(), {})
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        self.assertEqual(len(self.admissions()), 3)
        deny(self.request("offline-new"))
        self.assertEqual(len(self.rows(self.control)), 3)
        # Tamper with historical local evidence, not with the live monitor.
        db = sqlite3.connect(self.control)
        try:
            with db:
                db.execute("DELETE FROM monitor_observations WHERE tenant=? AND operation=?",("tenant","live-first"))
        finally:
            db.close()
        deny(first)
        print("PASS: fresh source, peer isolation, independent dynamic denial, durable rate, historical recovery")

    def test_window_expiry_and_clock_regression(self):
        # Deterministic transition test with a separately provisioned store;
        # this is not an elapsed-time performance or real-clock measurement.
        path = self.root / "transition.sqlite"
        provision(path,self.authority)
        cfg = self.config
        a,b,c = [self.request(f"transition-{i}") for i in range(3)]
        start = 1_000_000_000
        expiry = start + cfg["window_seconds"] * 10**9
        def record(request, ns):
            return admit(path,self.authority,cfg,request,grant_for(self.authority,request),ns)
        self.assertEqual(record(a,start),1)
        self.assertEqual(record(a,start+1),1)
        self.assertEqual(record(b,start+2),2)
        with self.assertRaises(PermissionError):
            record(c,expiry-1)
        self.assertEqual(record(c,expiry),2)
        with self.assertRaises(ValueError):
            record(c,expiry-1)
        with self.assertRaises(ValueError):
            admit(path,self.authority,dict(cfg,limit=3),c,grant_for(self.authority,c),expiry+1)


if __name__ == "__main__":
    unittest.main()
