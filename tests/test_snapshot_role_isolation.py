# SPDX-License-Identifier: Apache-2.0
"""Disposable Linux root qualification of the actual snapshot trust boundary."""
from concurrent.futures import ThreadPoolExecutor
import ctypes
import hashlib
import os
from pathlib import Path
import secrets
import shutil
import socket
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
import unittest

from runtime.mediation.bound_snapshot import identity, provision, grant_for, map_digest, MAX_CONTENT
from runtime.mediation.effect_protocol import canonical, decode, digest, MAX_MESSAGE
from runtime.mediation.signed_protocol import SNAPSHOT_GRANT, SNAPSHOT_RECEIPT, public_key, sign, verify

COORD, ACT, OUTSIDER = 65530, 65531, 65532
ROOT = Path(__file__).resolve().parents[1]


class FileAccessObserver:
    """Independent Linux kernel observer of the provisioned source inodes.

    Events may coalesce; this detects observed access, not exact syscall counts.
    Any lost/invalidated watch or overflow fails the experiment.
    """
    ACCESS = 0x00000001
    OPEN = 0x00000020
    CLOSE_NOWRITE = 0x00000010
    INVALID = 0x00000400 | 0x00000800 | 0x00004000 | 0x00008000
    EVENT = struct.Struct("=iIII")

    def __init__(self, paths):
        libc = ctypes.CDLL(None, use_errno=True)
        libc.inotify_init1.argtypes = [ctypes.c_int]
        libc.inotify_init1.restype = ctypes.c_int
        libc.inotify_add_watch.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_uint32]
        libc.inotify_add_watch.restype = ctypes.c_int
        self.fd = libc.inotify_init1(os.O_NONBLOCK | os.O_CLOEXEC)
        if self.fd < 0:
            raise OSError(ctypes.get_errno(), "inotify_init1")
        self.watches = {}
        try:
            for resource, path in paths.items():
                wd = libc.inotify_add_watch(self.fd, os.fsencode(path),
                    self.ACCESS | self.OPEN | self.CLOSE_NOWRITE | self.INVALID)
                if wd < 0 or wd in self.watches:
                    raise OSError(ctypes.get_errno(), "inotify_add_watch or duplicate inode")
                self.watches[wd] = resource
        except BaseException:
            self.close()
            raise

    def close(self):
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def drain(self):
        observed = {}
        while True:
            try:
                data = os.read(self.fd, 65536)
            except BlockingIOError:
                break
            if not data:
                raise ValueError("unexpected observer EOF")
            offset = 0
            while offset < len(data):
                if len(data) - offset < self.EVENT.size:
                    raise ValueError("truncated inotify event")
                wd, mask, _, name_len = self.EVENT.unpack_from(data, offset)
                offset += self.EVENT.size + name_len
                if offset > len(data) or mask & self.INVALID or wd not in self.watches:
                    raise ValueError("invalid, lost or overflowed inotify watch")
                resource = self.watches[wd]
                observed[resource] = observed.get(resource, 0) | mask
        return observed


class SnapshotFixture:
    def additional_authority(self):
        return {}

    def additional_coordinator_config(self):
        return {}

    def additional_actuator_config(self):
        return {}

    def setUp(self):
        self.assertTrue(sys.platform.startswith("linux") and os.geteuid() == 0,
                        "disposable Linux root fixture required")
        self.tmp = tempfile.TemporaryDirectory(prefix="pf-snapshot-", dir="/tmp")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.root.chmod(0o755)
        source = self.root / "runtime" / "mediation"
        shutil.copytree(ROOT / "runtime" / "mediation", source,
                        ignore=shutil.ignore_patterns("__pycache__"))
        for p in [source.parent, source, *source.rglob("*")]:
            p.chmod(0o755 if p.is_dir() else 0o644)
        self.client = self.root / "client.py"
        shutil.copyfile(ROOT / "tests/fixtures/snapshot_role_client.py", self.client)
        self.client.chmod(0o644)
        binary = self.root / "fileread-adapter"
        shutil.copyfile(Path(os.environ["PF_TEST_FILEREAD_BINARY"]).resolve(strict=True), binary)
        binary.chmod(0o555)
        registry_binary = self.root / "snapshot_registry_gate"
        shutil.copyfile(Path(os.environ["PF_TEST_REGISTRY_BINARY"]).resolve(strict=True), registry_binary)
        registry_binary.chmod(0o555)
        self.cdir, self.adir, self.sockdir, self.files = (
            self.root / name for name in ("coordinator", "actuator", "socket", "files"))
        for d in (self.cdir, self.adir, self.sockdir, self.files):
            d.mkdir(mode=0o700)
        self.original = bytes(range(256)) * (MAX_CONTENT // 256)
        self.document = self.files / "allowed.bin"
        self.document.write_bytes(self.original)
        os.chown(self.files, 0, ACT)
        self.files.chmod(0o750)
        os.chown(self.document, 0, ACT)
        self.document.chmod(0o440)
        self.sha = hashlib.sha256(self.original).hexdigest()
        self.grant, self.receipt = self.cdir / "grant.pem", self.adir / "receipt.pem"
        for key in (self.grant, self.receipt):
            subprocess.run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(key)],
                           check=True, capture_output=True, timeout=10)
        self.resources = {"document": "allowed.bin", "unregistered": "unregistered.bin",
                          "constrained": "constrained.bin", "wrong-kind": "wrong-kind.bin",
                          "spam": "spam.bin", "drift": "drift.bin", "failed-assumption": "failed-assumption.bin"}
        for resource, relative in self.resources.items():
            if resource != "document":
                path = self.files / relative
                path.write_bytes(self.original)
                os.chown(path, 0, ACT)
                path.chmod(0o440)
        self.allowed = tuple(("tenant", "alice", resource, self.sha) for resource in self.resources) + (
            ("other-tenant", "alice", "document", self.sha),)
        self.policy = {
            "accounts": [{"tenant": tenant, "budget": budget, "spam_limit_ppm": 100,
                          "assumption_epoch": "epoch-1"}
                         for tenant, budget in (("tenant", 8), ("other-tenant", 2))],
            "facts": [{"tenant": tenant, "subject": subject, "resource": resource,
                       "sha256": sha, "cost": 2, "spam_ppm": 101 if resource == "spam" else 100,
                       "assumption_epoch": "epoch-0" if resource == "drift" else "epoch-1",
                       "assumption_ok": resource != "failed-assumption"}
                      for tenant, subject, resource, sha in self.allowed],
        }
        def entry(resource, kind="FileRead", constrained=False):
            return {"effect_id": resource, "effect_type": kind,
                    "resource": str(self.files / self.resources[resource]),
                    "constraints": {"rate_limit": {"max_operations": 1, "window_ms": 1000,
                                                   "tolerance_ms": 0} if constrained else None,
                                    "resource_limits": None, "network_restrictions": None,
                                    "file_restrictions": None, "process_restrictions": None},
                    "metadata": {}, "created_at": 0, "expires_at": None}
        self.registry = self.root / "registry.json"
        self.registry_bytes = canonical([entry("document"), entry("constrained", constrained=True),
                                         entry("wrong-kind", kind="FileWrite"),
                                         entry("spam"), entry("drift"), entry("failed-assumption")])
        self.registry.write_bytes(self.registry_bytes)
        self.registry.chmod(0o444)
        self.authority = identity("snapshot-isolation", public_key(self.grant),
                                  public_key(self.receipt), self.allowed,
                                  registry_sha256=hashlib.sha256(self.registry_bytes).hexdigest(),
                                  resource_map_digest=map_digest(self.files, self.resources),
                                  policy_digest=digest(self.policy), **self.additional_authority())
        self.control, self.effect = self.cdir / "control.sqlite", self.adir / "effect.sqlite"
        provision(self.control, self.authority, "coordinator")
        provision(self.effect, self.authority, "actuator")
        self.sock = self.sockdir / "snapshot.sock"
        self.token = secrets.token_urlsafe(32)
        self.other_token = secrets.token_urlsafe(32)
        common = {"socket": str(self.sock), "authority": self.authority,
                  "allowed": self.allowed, "policy": self.policy}
        self.ccfg, self.acfg = self.cdir / "config.json", self.adir / "config.json"
        self.ccfg.write_bytes(canonical(common | {
            "store": str(self.control), "actuator_uid": ACT, "grant_private": str(self.grant),
            "principals": [["tenant", "alice", hashlib.sha256(self.token.encode()).hexdigest()],
                           ["other-tenant", "alice", hashlib.sha256(self.other_token.encode()).hexdigest()]]
        } | self.additional_coordinator_config()))
        self.acfg.write_bytes(canonical(common | {
            "store": str(self.effect), "coordinator_uid": COORD, "receipt_private": str(self.receipt),
            "resources": self.resources, "binary": str(binary), "root": str(self.files),
            "registry_binary": str(registry_binary), "registry_path": str(self.registry)
        } | self.additional_actuator_config()))
        for directory, uid in ((self.cdir, COORD), (self.adir, ACT)):
            for p in directory.iterdir():
                os.chown(p, uid, uid)
                p.chmod(0o600)
            os.chown(directory, uid, uid)
        os.chown(self.sockdir, ACT, ACT)
        self.sockdir.chmod(0o755)
        self.env = {"PATH": "/usr/bin:/bin", "PYTHONPATH": str(self.root),
                    "PYTHONDONTWRITEBYTECODE": "1"}
        self.server = subprocess.Popen(
            [sys.executable, "-m", "runtime.mediation.snapshot_socket", str(self.acfg)],
            cwd=self.root, env=self.env, user=ACT, group=ACT, extra_groups=[], umask=0o077,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(self.stop)
        for _ in range(100):
            self.assertIsNone(self.server.poll(), "actuator startup failed")
            try:
                with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as probe:
                    probe.connect(str(self.sock))
                break
            except (FileNotFoundError, ConnectionRefusedError):
                time.sleep(0.05)
        else:
            self.fail("snapshot socket not ready")

    def stop(self):
        if self.server.poll() is None:
            self.server.terminate()
            try:
                self.server.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.server.kill()
                self.server.wait(timeout=5)

    def as_user(self, uid, args, data=None):
        return subprocess.run([sys.executable, *args], cwd=self.root, env=self.env,
                              user=uid, group=uid, extra_groups=[], umask=0o077,
                              input=data, capture_output=True, timeout=60)

    def request(self, operation="read", **overrides):
        return dict(tenant="tenant", subject="alice", operation=operation,
                    resource="document", sha256=self.sha) | overrides

    def execute(self, request, *, drop=False, token=None, **controls):
        return self.as_user(COORD, [str(self.client), str(self.ccfg)], canonical({
            "token": self.token if token is None else token, "request": request, "drop_ack": drop
        } | controls))

    def rows(self, path):
        db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
        try:
            return db.execute("SELECT grant,content,receipt FROM snapshots ORDER BY operation").fetchall()
        finally:
            db.close()

    def charges(self, path):
        db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
        try:
            return db.execute("SELECT tenant,operation,cost FROM policy_charges ORDER BY tenant,operation").fetchall()
        finally:
            db.close()

    def direct_grant(self, request):
        envelope = sign(self.grant, SNAPSHOT_GRANT, grant_for(self.authority, request))
        code = ("import sys; from runtime.mediation.effect_protocol import decode; "
                "from runtime.mediation.snapshot_socket import exchange; "
                "exchange(sys.argv[1],int(sys.argv[2]),decode(sys.stdin.buffer.read()))")
        return self.as_user(COORD, ["-c", code, str(self.sock), str(ACT)], canonical(envelope))

class SnapshotIsolationTests(SnapshotFixture, unittest.TestCase):
    def test_policy_refusals_before_reservation_and_at_actuator(self):
        for resource in ("spam", "drift", "failed-assumption"):
            request = self.request(resource, resource=resource)
            result = self.execute(request)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
            # Valid grant signer and peer UID, but policy independently denies.
            result = self.direct_grant(request)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
        # The caller cannot supply its own cost or classification.
        self.assertNotEqual(self.execute(self.request(cost=0, spam_ppm=0)).returncode, 0)
        for path in (self.control, self.effect):
            self.assertEqual(self.rows(path), [])
            self.assertEqual(self.charges(path), [])

    def test_concurrent_budget_isolation_and_replay(self):
        with ThreadPoolExecutor(max_workers=6) as pool:
            outcomes = list(pool.map(lambda i: self.execute(self.request(f"op-{i}")), range(7)))
        successes = [i for i, result in enumerate(outcomes) if result.returncode == 0]
        self.assertEqual(len(successes), 4)
        self.assertTrue(all(result.stdout == (self.original if i in successes else b"")
                            for i, result in enumerate(outcomes)))
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        self.assertEqual(sum(row[2] for row in self.charges(self.control)), 8)
        self.assertEqual(self.execute(self.request(f"op-{successes[0]}")).stdout, self.original)
        self.assertNotEqual(self.direct_grant(self.request("over-budget")).returncode, 0)
        self.assertEqual(len(self.charges(self.effect)), 4)
        other = self.request("op-0", tenant="other-tenant")
        self.assertNotEqual(self.execute(other).returncode, 0)
        self.assertEqual(self.execute(other, token=self.other_token).stdout, self.original)
        self.assertNotEqual(self.execute(self.request("over", tenant="other-tenant"),
                                         token=self.other_token).returncode, 0)
        self.assertEqual(self.charges(self.control), self.charges(self.effect))

    def test_policy_digest_tampering_refuses_before_dispatch(self):
        cfg = decode(self.ccfg.read_bytes())
        cfg["policy"]["accounts"][0]["budget"] = 100
        self.ccfg.write_bytes(canonical(cfg))
        result = self.execute(self.request())
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(self.rows(self.control), [])
        self.assertEqual(self.rows(self.effect), [])
        self.assertEqual(self.charges(self.control), [])
        self.assertEqual(self.charges(self.effect), [])

    def test_independent_access_and_commit_observation(self):
        observer = FileAccessObserver({key: self.files / value for key, value in self.resources.items()})
        self.addCleanup(observer.close)
        # Calibrate every inode watch via an independent root read, then drain.
        for resource, relative in self.resources.items():
            with (self.files / relative).open("rb") as stream:
                self.assertEqual(stream.read(1), self.original[:1])
            masks = observer.drain()
            self.assertEqual(set(masks), {resource})
            self.assertEqual(masks[resource] & (observer.OPEN | observer.ACCESS),
                             observer.OPEN | observer.ACCESS)
        self.assertEqual(observer.drain(), {})
        cases = []

        def denied(label, request, direct=False, token=None):
            before = self.rows(self.effect)
            charges = self.charges(self.effect)
            result = self.direct_grant(request) if direct else self.execute(request, token=token)
            self.assertNotEqual(result.returncode, 0, label)
            self.assertEqual(result.stdout, b"", label)
            observed = observer.drain()
            self.assertEqual(observed, {}, label)
            self.assertEqual(self.rows(self.effect), before, label)
            self.assertEqual(self.charges(self.effect), charges, label)
            cases.append({"case": label, "request": request,
                          "observed_masks": observed, "actuator_rows_before": len(before),
                          "actuator_rows_after": len(before), "outcome": "denied"})

        denied("wrong-credential", self.request("wrong-credential"), token="x" * 32)
        denied("wrong-principal", self.request("wrong-principal", subject="bob"), direct=True)
        for resource in ("unregistered", "constrained", "wrong-kind", "spam", "drift", "failed-assumption"):
            denied(resource, self.request(resource, resource=resource), direct=True)
        for index in range(4):
            request = self.request(f"observed-{index}")
            result = self.execute(request)
            self.assertEqual(result.returncode, 0, result.stderr[:1000])
            self.assertEqual(result.stdout, self.original)
            masks = observer.drain()
            self.assertEqual(set(masks), {"document"})
            self.assertEqual(masks["document"] & (observer.OPEN | observer.ACCESS),
                             observer.OPEN | observer.ACCESS)
            self.assertEqual(len(self.rows(self.effect)), index + 1)
            cases.append({"case": request["operation"], "request": request,
                          "observed_masks": masks, "actuator_rows_before": index,
                          "actuator_rows_after": index + 1, "outcome": "committed"})
        denied("over-budget", self.request("over-budget"), direct=True)
        replay = self.request("observed-0")
        result = self.execute(replay)
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(observer.drain(), {})
        self.assertEqual(len(self.rows(self.effect)), 4)
        cases.append({"case": "replay", "request": replay, "observed_masks": {},
                      "actuator_rows_before": 4, "actuator_rows_after": 4, "outcome": "replayed"})
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        self.assertEqual(sum(row[2] for row in self.charges(self.effect)), 8)

        # Read independent committed stores, not a workload-supplied verdict.
        receipts = []
        for encoded_grant, content, encoded_receipt in self.rows(self.effect):
            grant, receipt = decode(encoded_grant), decode(encoded_receipt)
            self.assertEqual(grant, grant_for(self.authority, grant["request"]))
            observed = verify(bytes.fromhex(self.authority["receipt_public"]), SNAPSHOT_RECEIPT, receipt)
            self.assertEqual(observed, {"grant_digest": digest(grant), "sha256": self.sha,
                                        "size": MAX_CONTENT, "status": "snapshot_committed"})
            self.assertEqual(hashlib.sha256(content).hexdigest(), observed["sha256"])
            receipts.append({"grant": grant, "receipt": receipt, "content_sha256": observed["sha256"]})
        self.assertEqual({r["grant"]["request"]["operation"] for r in receipts},
                         {f"observed-{i}" for i in range(4)})
        output = os.environ.get("PF_SNAPSHOT_OBSERVATION_REPORT")
        if output:
            report = {
                "contract": "pf-disposable-snapshot-observation-v1",
                "source": os.environ["PF_OBSERVATION_SOURCE"],
                "run_id": os.environ["PF_OBSERVATION_RUN"],
                "run_attempt": os.environ["PF_OBSERVATION_ATTEMPT"],
                "authority": self.authority,
                "cases": cases,
                "actuator_charges": self.charges(self.effect),
                "coordinator_charges": self.charges(self.control),
                "committed_receipts": receipts,
                "boundary": "Linux inode access masks and local durable SQLite stores; not production runtime or remote ledger",
            }
            with Path(output).open("xb") as stream:
                stream.write(canonical(report) + b"\n")
            Path(output).chmod(0o644)

    def test_distinct_roles_and_full_size_snapshot(self):
        probe = ("import os,sys; assert os.getuid()==int(sys.argv[1]); "
                 "assert os.getgroups()==[]; "
                 "assert all(not os.access(p,os.R_OK) and not os.access(p,os.W_OK) for p in sys.argv[2:])")
        for uid, paths in ((COORD, (self.receipt, self.effect, self.document)),
                           (ACT, (self.grant, self.control)),
                           (OUTSIDER, (self.grant, self.receipt, self.document))):
            result = self.as_user(uid, ["-c", probe, str(uid), *map(str, paths)])
            self.assertEqual(result.returncode, 0, result.stderr[:1000])
        result = self.execute(self.request())
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        grant, content, receipt = self.rows(self.effect)[0]
        observed = verify(public_key(self.receipt), SNAPSHOT_RECEIPT, decode(receipt))
        self.assertEqual(observed["sha256"], self.sha)
        self.assertEqual(observed["size"], MAX_CONTENT)

    def test_peer_uid_and_scope_refusal(self):
        envelope = sign(self.grant, SNAPSHOT_GRANT, grant_for(self.authority, self.request("outside")))
        code = ("import sys; from runtime.mediation.effect_protocol import decode; "
                "from runtime.mediation.snapshot_socket import exchange; "
                "exchange(sys.argv[1],int(sys.argv[2]),decode(sys.stdin.buffer.read()))")
        for uid, expected in ((OUTSIDER, ACT), (COORD, OUTSIDER)):
            result = self.as_user(uid, ["-c", code, str(self.sock), str(expected)], canonical(envelope))
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
        for request in (self.request(subject="bob"), self.request(sha256="0"*64)):
            result = self.execute(request)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
        signed_wrong_scope = sign(self.grant, SNAPSHOT_GRANT,
                                  grant_for(self.authority, self.request("wrong", subject="bob")))
        result = self.as_user(COORD, ["-c", code, str(self.sock), str(ACT)], canonical(signed_wrong_scope))
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.rows(self.effect), [])
        self.assertEqual(self.rows(self.control), [])

    def test_lost_ack_recovers_after_source_removal(self):
        request = self.request()
        result = self.execute(request, drop=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertIsNone(self.rows(self.control)[0][1])
        self.assertEqual(self.rows(self.effect)[0][1], self.original)
        self.assertEqual(self.charges(self.control), [("tenant", "read", 2)])
        self.assertEqual(self.charges(self.control), self.charges(self.effect))
        self.document.unlink()
        result = self.execute(request)
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(self.rows(self.control), self.rows(self.effect))
        self.assertEqual(self.charges(self.control), [("tenant", "read", 2)])
        self.assertEqual(self.charges(self.control), self.charges(self.effect))

    def test_rust_registry_is_independent_of_signed_scope(self):
        # All three are validly scoped and point to real files of the right digest.
        # Only the actual Rust registry excludes them.
        for resource in ("unregistered", "constrained", "wrong-kind"):
            result = self.execute(self.request(resource, resource=resource))
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
        self.assertEqual(self.rows(self.effect), [])
        rows = self.rows(self.control)
        self.assertEqual(len(rows), 3)
        self.assertTrue(all(row[1:] == (None, None) for row in rows))
        result = self.execute(self.request())
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)
        self.assertEqual(len(self.rows(self.effect)), 1)

    def test_registry_bytes_are_bound_before_new_effect(self):
        self.registry.write_bytes(b"[]")
        result = self.execute(self.request())
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(self.rows(self.effect), [])
        self.assertIsNone(self.rows(self.control)[0][1])
        self.registry.write_bytes(self.registry_bytes)
        result = self.execute(self.request())
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)

    def test_oversized_request_frame_refused_then_valid_request(self):
        code = ("import socket,struct,sys; "
                "s=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM); s.settimeout(5); "
                "s.connect(sys.argv[1]); s.sendall(struct.pack('!I',int(sys.argv[2]))); "
                "assert s.recv(1)==b''")
        result = self.as_user(COORD, ["-c", code, str(self.sock), str(MAX_MESSAGE + 1)])
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(self.rows(self.effect), [])
        result = self.execute(self.request())
        self.assertEqual(result.returncode, 0, result.stderr[:1000])
        self.assertEqual(result.stdout, self.original)


if __name__ == "__main__":
    unittest.main()
