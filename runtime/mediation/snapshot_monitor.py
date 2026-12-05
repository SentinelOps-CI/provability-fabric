# SPDX-License-Identifier: Apache-2.0
"""Separate Linux monitor: fresh operator observation and measured admission rate.

Trusted root publishes state; this monitor does not infer scientific truth or
semantic spam. Distinct operations admitted within a sliding monotonic window
are counted durably. Both roles present the same signed operation grant.
"""
import os
from pathlib import Path
import socket
import sqlite3
import stat
import subprocess
import sys
import time

from .kernel_approval import approval_binding
from .bound_snapshot import grant_for, identity, ledger_key, scope, validate_request
from .effect_protocol import canonical, decode, digest, MAX_MESSAGE
from .signed_protocol import SNAPSHOT_GRANT, SNAPSHOT_OBSERVATION, SNAPSHOT_MONITOR_REFUSAL, public_key, sign, verify
from .snapshot_monitor_protocol import HEX, monitor_binding, validate_config, refusal_payload
from .snapshot_refusal import LIVE_REASONS, PolicyRefusal
from .snapshot_policy import decision, validate_policy
from .snapshot_socket import check_peer, read_frame, write_frame
from .signed_socket import PEER


def boot_id():
    return Path("/proc/sys/kernel/random/boot_id").read_text().strip()


def provision(path, authority):
    with Path(path).open("xb"):
        pass
    db = sqlite3.connect(path)
    try:
        with db:
            db.executescript("""
                CREATE TABLE identity(binding BLOB NOT NULL, boot TEXT NOT NULL, last_ns INTEGER NOT NULL);
                CREATE TABLE admissions(tenant TEXT NOT NULL, operation TEXT NOT NULL,
                    grant_digest TEXT NOT NULL, admitted_ns INTEGER NOT NULL,
                    PRIMARY KEY(tenant,operation));
            """)
            db.execute("INSERT INTO identity VALUES(?,?,?)", (canonical(authority), boot_id(), 0))
    finally:
        db.close()


def observe_state(path, config, now):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_uid != 0 or info.st_mode & 0o022:
            raise PermissionError("untrusted assumption state source")
        raw = stream.read(MAX_MESSAGE + 1)
    state = decode(raw)
    if (type(state) is not dict or set(state) != {"epoch", "healthy", "observed_at"}
            or type(state["epoch"]) is not str or type(state["healthy"]) is not bool
            or type(state["observed_at"]) is not int):
        raise ValueError("invalid assumption observation")
    if not 0 <= now - state["observed_at"] <= config["max_age_seconds"]:
        raise PolicyRefusal("live_stale")
    if state["epoch"] != config["epoch"]:
        raise PolicyRefusal("live_epoch")
    if not state["healthy"]:
        raise PolicyRefusal("live_unhealthy")
    return state


def admit(path, authority, config, request, grant, now_ns):
    if digest(validate_config(config)) != authority["monitor_config_digest"]:
        raise ValueError("monitor admission configuration mismatch")
    db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=rw", uri=True,
                         timeout=2, isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        db.execute("BEGIN IMMEDIATE")
        identity_rows = db.execute("SELECT binding,boot,last_ns FROM identity").fetchall()
        if (len(identity_rows) != 1 or identity_rows[0][:2] != (canonical(authority), boot_id())
                or not 0 <= identity_rows[0][2] <= now_ns):
            raise ValueError("monitor store identity or clock regression")
        db.execute("UPDATE identity SET last_ns=?", (now_ns,))
        cutoff = now_ns - config["window_seconds"] * 10**9
        db.execute("DELETE FROM admissions WHERE admitted_ns<=?", (cutoff,))
        key = request["tenant"], request["operation"]
        row = db.execute("SELECT grant_digest FROM admissions WHERE tenant=? AND operation=?", key).fetchone()
        count = db.execute("SELECT COUNT(*) FROM admissions WHERE tenant=?", (key[0],)).fetchone()[0]
        if row is None:
            if count >= config["limit"]:
                raise PolicyRefusal("live_rate")
            db.execute("INSERT INTO admissions VALUES(?,?,?,?)", (*key, digest(grant), now_ns))
            count += 1
        elif row != (digest(grant),):
            raise ValueError("conflicting live admission")
        if not 1 <= count <= config["limit"]:
            raise ValueError("inconsistent live admission state")
        db.commit()
        return count
    except BaseException:
        db.rollback()
        raise
    finally:
        db.close()


def exchange(path, uid, envelope, nonce):
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as peer:
        peer.settimeout(2)
        peer.connect(str(path))
        check_peer(peer, uid)
        write_frame(peer, canonical({"grant": envelope, "nonce": nonce}), MAX_MESSAGE)
        return decode(read_frame(peer, MAX_MESSAGE, time.monotonic() + 3))


def serve(cfg):
    authority = cfg["authority"]
    allowed = tuple(map(tuple, cfg["allowed"]))
    config = validate_config(cfg["monitor_config"])
    private = Path(cfg["private"])
    roles = {cfg["coordinator_uid"]: "coordinator", cfg["actuator_uid"]: "actuator"}
    if len(roles) != 2 or os.getuid() in roles:
        raise ValueError("distinct monitor roles required")
    if (digest(config) != authority["monitor_config_digest"]
            or identity(authority["deployment"], bytes.fromhex(authority["grant_public"]),
                        bytes.fromhex(authority["receipt_public"]), allowed,
                        registry_sha256=authority["registry_sha256"],
                        resource_map_digest=authority["resource_map_digest"],
                        policy_digest=authority["policy_digest"], ledger_public=ledger_key(authority),
                        monitor_public=public_key(private), monitor_config_digest=digest(config),
                        **approval_binding(authority)) != authority):
        raise ValueError("monitor authority mismatch")
    validate_policy(cfg["policy"], allowed)
    if digest(cfg["policy"]) != authority["policy_digest"]:
        raise ValueError("monitor static policy mismatch")
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind(cfg["socket"])
        os.chmod(cfg["socket"], 0o666)
        listener.listen(8)
        while True:
            peer, _ = listener.accept()
            with peer:
                try:
                    _, uid, _ = PEER.unpack(peer.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, PEER.size))
                    if uid not in roles:
                        raise PermissionError("unknown monitor peer")
                    pair = decode(read_frame(peer, MAX_MESSAGE, time.monotonic() + 2))
                    if (type(pair) is not dict or set(pair) != {"grant", "nonce"}
                            or type(pair["nonce"]) is not str or not HEX.fullmatch(pair["nonce"])):
                        raise ValueError("invalid monitor request")
                    grant = verify(bytes.fromhex(authority["grant_public"]), SNAPSHOT_GRANT, pair["grant"])
                    request = validate_request(grant["request"])
                    if grant != grant_for(authority, request) or scope(request) not in allowed:
                        raise PermissionError("monitor scope refused")
                    decision(cfg["policy"], allowed, request, authority["policy_digest"])
                    if public_key(private) != bytes.fromhex(authority["monitor_public"]):
                        raise ValueError("monitor signing key changed")
                    now = int(time.time())
                    try:
                        state = observe_state(cfg["state"], config, now)
                        count = admit(cfg["store"], authority, config, request, grant, time.monotonic_ns())
                        issued = int(time.time())
                        if not 0 <= issued - state["observed_at"] <= config["max_age_seconds"]:
                            raise PolicyRefusal("live_stale")
                    except PolicyRefusal as refusal:
                        if refusal.reason not in LIVE_REASONS:
                            raise
                        payload = refusal_payload(authority, grant, roles[uid], pair["nonce"],
                                                  refusal.reason, int(time.time()))
                        write_frame(peer, canonical(sign(private, SNAPSHOT_MONITOR_REFUSAL, payload)), MAX_MESSAGE)
                        continue
                    payload = {"authority": digest(authority), "grant_digest": digest(grant),
                               "role": roles[uid], "nonce": pair["nonce"], "config_digest": digest(config),
                               "state_digest": digest(state), "epoch": state["epoch"],
                               "source_time": state["observed_at"], "issued_at": issued,
                               "admitted_count": count, "limit": config["limit"]}
                    write_frame(peer, canonical(sign(private, SNAPSHOT_OBSERVATION, payload)), MAX_MESSAGE)
                except (OSError, ValueError, KeyError, TypeError, RecursionError,
                        sqlite3.Error, subprocess.SubprocessError):
                    continue


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(2)
    serve(decode(Path(sys.argv[1]).read_bytes()))
