# SPDX-License-Identifier: Apache-2.0
"""Narrow reference: exact principal-bound read via the real Rust adapter.

The effect is a committed immutable snapshot in the actuator store. Reading a
file is not itself rollbackable. Disclosure to the caller is gated on durable
coordinator acknowledgment. Both roles and their operator configuration are
trusted; this module is not a production policy engine or transport.
"""
from contextlib import contextmanager
import hashlib
import hmac
import json
from pathlib import Path
import re
import sqlite3
import subprocess

from .effect_protocol import ID, canonical, decode, digest
from .snapshot_policy import charge, decision
from .kernel_approval import approval_binding, verify_approval
from .snapshot_refusal import PolicyRefusal
from .snapshot_ledger_protocol import verify_ack
from .snapshot_monitor_protocol import monitor_binding, obtain, verify_observation
from .signed_protocol import (
    SNAPSHOT_GRANT, SNAPSHOT_RECEIPT, binding, public_key, sign, verify, validate_public,
)

MAX_CONTENT = 65536
MAX_REGISTRY = 65536
FIELDS = {"tenant", "subject", "operation", "resource", "sha256"}
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


def validate_request(request):
    if (type(request) is not dict or set(request) != FIELDS
            or not all(type(request[k]) is str and ID.fullmatch(request[k])
                       for k in FIELDS - {"sha256"})
            or type(request["sha256"]) is not str
            or not SHA256.fullmatch(request["sha256"])):
        raise ValueError("invalid snapshot request")
    return dict(request)


def scope(request):
    return tuple(request[k] for k in ("tenant", "subject", "resource", "sha256"))


def identity(deployment, grant_public, receipt_public, allowed, *,
             registry_sha256=None, resource_map_digest=None, policy_digest=None,
             ledger_public=None, monitor_public=None, monitor_config_digest=None,
             kernel_approval_digest=None):
    # Exact tuples only; no wildcard or unevaluated policy condition.
    rows = tuple(allowed)
    for row in rows:
        if type(row) is not tuple or len(row) != 4:
            raise ValueError("invalid scope")
        validate_request(dict(zip(("tenant", "subject", "resource", "sha256"), row))
                         | {"operation": "validation"})
    if not 1 <= len(rows) <= 128 or len(set(rows)) != len(rows):
        raise ValueError("invalid scope set")
    result = binding(deployment, grant_public, receipt_public) | {
        "scope_digest": digest(sorted(rows))
    }
    if registry_sha256 is not None or resource_map_digest is not None:
        if not all(type(value) is str and SHA256.fullmatch(value)
                   for value in (registry_sha256, resource_map_digest)):
            raise ValueError("invalid registry or resource map binding")
        result |= {"registry_sha256": registry_sha256,
                   "resource_map_digest": resource_map_digest}
    if policy_digest is not None:
        if type(policy_digest) is not str or not SHA256.fullmatch(policy_digest) or registry_sha256 is None:
            raise ValueError("invalid snapshot policy binding")
        result["policy_digest"] = policy_digest
    if ledger_public is not None:
        validate_public(ledger_public)
        if policy_digest is None or ledger_public in (grant_public, receipt_public):
            raise ValueError("distinct ledger authority and pinned policy required")
        result["ledger_public"] = ledger_public.hex()
    if monitor_public is not None or monitor_config_digest is not None:
        validate_public(monitor_public)
        if (policy_digest is None or monitor_public in (grant_public, receipt_public, ledger_public)
                or type(monitor_config_digest) is not str or not SHA256.fullmatch(monitor_config_digest)):
            raise ValueError("invalid independent monitor authority")
        result |= {"monitor_public": monitor_public.hex(), "monitor_config_digest": monitor_config_digest,
                   "monitor_evidence_contract": "bound-observations-v1"}
    if kernel_approval_digest is not None:
        if (type(kernel_approval_digest) is not str or not SHA256.fullmatch(kernel_approval_digest)
                or ledger_public is None or monitor_public is None):
            raise ValueError("kernel approval profile requires monitor and ledger authorities")
        result["kernel_approval_digest"] = kernel_approval_digest
    return result


def ledger_key(authority):
    return bytes.fromhex(authority["ledger_public"]) if "ledger_public" in authority else None


def map_digest(root, resources):
    """Bind the exact operator-provisioned lexical resource map."""
    root = Path(root)
    if not root.is_absolute() or ".." in root.parts or type(resources) is not dict:
        raise ValueError("invalid provisioned resource map")
    for resource, relative in resources.items():
        if (type(resource) is not str or not ID.fullmatch(resource)
                or type(relative) is not str or not relative
                or Path(relative).is_absolute() or ".." in Path(relative).parts
                or not Path(relative).parts):
            raise ValueError("invalid provisioned resource map entry")
    return digest({"root": str(root), "resources": resources})


def check_registry(binary, path, expected, resource):
    """Invoke the existing Rust registry against independently pinned bytes."""
    with Path(path).open("rb") as stream:
        raw = stream.read(MAX_REGISTRY + 1)
    if len(raw) > MAX_REGISTRY or not hmac.compare_digest(hashlib.sha256(raw).hexdigest(), expected):
        raise PermissionError("snapshot registry digest mismatch")
    proc = subprocess.run([str(binary), resource], input=raw, env={},
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                          timeout=10, check=False)
    if proc.returncode != 0:
        raise PermissionError("Rust effect registry refused snapshot")


def grant_for(authority, request):
    return {"authority": digest(authority), "request": validate_request(request)}


def receipt_for(grant, content, observation=None):
    expected = grant["request"]["sha256"]
    if (type(content) is not bytes or len(content) > MAX_CONTENT
            or not hmac.compare_digest(hashlib.sha256(content).hexdigest(), expected)):
        raise ValueError("snapshot bytes mismatch")
    payload = {"grant_digest": digest(grant), "sha256": expected,
               "size": len(content), "status": "snapshot_committed"}
    if observation is not None:
        payload["actuator_observation"] = observation
    return payload


def verify_result(authority, grant, result):
    if type(result) is not tuple or len(result) != 2:
        raise ValueError("invalid snapshot response")
    content, receipt = result
    payload = verify(bytes.fromhex(authority["receipt_public"]), SNAPSHOT_RECEIPT, receipt)
    observation = None
    if "monitor_public" in authority:
        observation = verify_observation(authority, grant, "actuator", payload["actuator_observation"])
    expected = receipt_for(grant, content, observation)
    if payload != expected:
        raise ValueError("wrong signed snapshot receipt")
    return content, receipt


@contextmanager
def transaction(path, authority, role):
    db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=rw",
                         uri=True, timeout=10, isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        db.execute("PRAGMA foreign_keys=ON")
        db.execute("BEGIN IMMEDIATE")
        if db.execute("SELECT role, binding FROM identity WHERE id=1").fetchone() != (
                role, canonical(authority)):
            raise ValueError("snapshot store binding mismatch")
        yield db
        db.commit()
    except BaseException:
        db.rollback()
        raise
    finally:
        db.close()


def provision(path, authority, role):
    if role not in ("coordinator", "actuator"):
        raise ValueError("invalid snapshot role")
    with Path(path).open("xb"):
        pass
    db = sqlite3.connect(path, isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        db.executescript("""
            BEGIN IMMEDIATE;
            CREATE TABLE identity(id INTEGER PRIMARY KEY CHECK(id=1), role TEXT, binding BLOB);
            CREATE TABLE snapshots(
                tenant TEXT NOT NULL, operation TEXT NOT NULL, grant BLOB NOT NULL,
                content BLOB, receipt BLOB,
                PRIMARY KEY(tenant, operation),
                CHECK((content IS NULL) = (receipt IS NULL)));
            CREATE TABLE policy_charges(
                tenant TEXT NOT NULL, operation TEXT NOT NULL,
                cost INTEGER NOT NULL CHECK(typeof(cost)='integer' AND cost BETWEEN 1 AND 1000000000000),
                PRIMARY KEY(tenant, operation),
                FOREIGN KEY(tenant, operation) REFERENCES snapshots(tenant, operation)
                    DEFERRABLE INITIALLY DEFERRED);
            CREATE TABLE ledger_acks(
                tenant TEXT NOT NULL, operation TEXT NOT NULL, acknowledgment BLOB NOT NULL,
                PRIMARY KEY(tenant, operation),
                FOREIGN KEY(tenant, operation) REFERENCES snapshots(tenant, operation));
            CREATE TABLE monitor_observations(
                tenant TEXT NOT NULL, operation TEXT NOT NULL, observation BLOB NOT NULL,
                PRIMARY KEY(tenant, operation),
                FOREIGN KEY(tenant, operation) REFERENCES snapshots(tenant, operation)
                    DEFERRABLE INITIALLY DEFERRED);
        """)
        db.execute("INSERT INTO identity VALUES(1,?,?)", (role, canonical(authority)))
        db.commit()
    finally:
        db.close()


def _read_snapshot(binary, root, relative, sha256):
    # Operator-provisioned trusted stable root, path and executable.
    root, relative = Path(root), Path(relative)
    if not root.is_absolute() or relative.is_absolute() or ".." in relative.parts:
        raise ValueError("invalid provisioned snapshot path")
    proc = subprocess.run([str(binary), "--bound-json", str(root / relative), sha256],
                          env={"PF_FILE_READ_ROOT": str(root)}, stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=10, check=False)
    # The binary is trusted, and its output bounded by the 64 KiB snapshot limit.
    if proc.returncode or len(proc.stdout) > 4 * MAX_CONTENT + 1024:
        raise ValueError("adapter refused snapshot")
    def unique(pairs):
        out = {}
        for key, value in pairs:
            if key in out:
                raise ValueError("duplicate adapter field")
            out[key] = value
        return out
    value = json.loads(proc.stdout, object_pairs_hook=unique)
    if (type(value) is not dict or set(value) != {"type", "sha256", "size", "content"}
            or value["type"] != "bound_file_snapshot" or value["sha256"] != sha256
            or type(value["size"]) is not int or type(value["content"]) is not list
            or len(value["content"]) != value["size"] or value["size"] > MAX_CONTENT
            or not all(type(x) is int and 0 <= x <= 255 for x in value["content"])):
        raise ValueError("invalid adapter snapshot")
    content = bytes(value["content"])
    if not hmac.compare_digest(hashlib.sha256(content).hexdigest(), sha256):
        raise ValueError("adapter digest mismatch")
    return content


def monitor_record(db, authority, grant, envelope, role, key, transport, *, existing):
    if ("monitor_public" in authority) != (transport is not None):
        raise ValueError("monitor transport must match pinned authority")
    row = db.execute("SELECT observation FROM monitor_observations WHERE tenant=? AND operation=?", key).fetchone()
    if transport is None:
        if row is not None:
            raise ValueError("unexpected observation")
        return
    if existing:
        if row is None:
            raise ValueError("missing historical observation")
        return verify_observation(authority, grant, role, decode(row[0]))
    if row is not None:
        raise ValueError("orphan monitor observation")
    observation = obtain(authority, grant, envelope, role, transport)
    db.execute("INSERT INTO monitor_observations VALUES(?,?,?)", (*key, canonical(observation)))
    return observation


def actuate(path, authority, allowed, receipt_private, resources, binary, root, envelope,
            *, registry_binary=None, registry_path=None, policy=None, monitor_transport=None,
            kernel_approval=None):
    pinned_registry = authority.get("registry_sha256")
    if pinned_registry is not None:
        if registry_binary is None or registry_path is None:
            raise PermissionError("snapshot registry required")
        actual_map = map_digest(root, resources)
    else:
        if registry_binary is not None or registry_path is not None:
            raise ValueError("registry configuration requires pinned authority")
        actual_map = None
    if identity(authority["deployment"], bytes.fromhex(authority["grant_public"]),
                public_key(receipt_private), allowed, registry_sha256=pinned_registry,
                resource_map_digest=actual_map, policy_digest=authority.get("policy_digest"),
                ledger_public=ledger_key(authority), **monitor_binding(authority), **approval_binding(authority)) != authority:
        raise ValueError("actuator authority mismatch")
    grant = verify(bytes.fromhex(authority["grant_public"]), SNAPSHOT_GRANT, envelope)
    if type(grant) is not dict or set(grant) != {"authority", "request"}:
        raise ValueError("invalid snapshot grant")
    request = validate_request(grant["request"])
    if grant != grant_for(authority, request) or scope(request) not in allowed:
        raise PermissionError("snapshot scope refused")
    approved = decision(policy, allowed, request, authority.get("policy_digest"))
    verify_approval(authority, kernel_approval, request, approved[0] if approved else None, fresh=False)
    if request["resource"] not in resources:
        raise PermissionError("unprovisioned resource")
    if pinned_registry is not None:
        check_registry(registry_binary, registry_path, pinned_registry,
                       str(Path(root) / resources[request["resource"]]))
    key = request["tenant"], request["operation"]
    encoded = canonical(grant)
    with transaction(path, authority, "actuator") as db:
        row = db.execute("SELECT grant,content,receipt FROM snapshots WHERE tenant=? AND operation=?", key).fetchone()
        if row is not None:
            if row[0] != encoded:
                raise ValueError("conflicting snapshot operation")
            if row[1] is None:
                # An earlier process may already have read the protected
                # resource. A pending row never authorizes a second read.
                raise ValueError("ambiguous actuator reservation; reconciliation required")
            charge(db, key, approved, existing=True)
            observation = monitor_record(db, authority, grant, envelope, "actuator", key, monitor_transport, existing=True)
            result = verify_result(authority, grant, (row[1], decode(row[2])))
            if result[1]["payload"].get("actuator_observation") != observation:
                raise ValueError("actuator observation disagrees with committed receipt")
            return result
        verify_approval(authority, kernel_approval, request, approved[0] if approved else None, fresh=True)
        charge(db, key, approved, existing=False)
        observation = monitor_record(db, authority, grant, envelope, "actuator", key, monitor_transport, existing=False)
        db.execute("INSERT INTO snapshots VALUES(?,?,?,NULL,NULL)", (*key, encoded))

    # The reservation, charge and monitor observation are committed before the
    # first actual adapter invocation. The owning call alone may advance it.
    # Failures or process termination leave the row pending; no recovery call
    # repeats the read, refunds the charge or reconstructs unobserved success.
    verify_approval(authority, kernel_approval, request, approved[0] if approved else None, fresh=True)
    content = _read_snapshot(binary, root, resources[request["resource"]], request["sha256"])
    receipt = sign(receipt_private, SNAPSHOT_RECEIPT, receipt_for(grant, content, observation))
    verify_result(authority, grant, (content, receipt))
    with transaction(path, authority, "actuator") as db:
        row = db.execute("SELECT grant,content,receipt FROM snapshots WHERE tenant=? AND operation=?", key).fetchone()
        if row != (encoded, None, None):
            raise ValueError("actuator reservation changed during effect")
        charge(db, key, approved, existing=True)
        stored = monitor_record(db, authority, grant, envelope, "actuator", key, monitor_transport, existing=True)
        if stored != observation:
            raise ValueError("actuator observation changed during effect")
        changed = db.execute("UPDATE snapshots SET content=?,receipt=? WHERE tenant=? AND operation=? AND grant=? AND content IS NULL AND receipt IS NULL",
                             (content, canonical(receipt), *key, encoded))
        if changed.rowcount != 1:
            raise ValueError("actuator commitment failed")
    return content, receipt


def committed_content(db, authority, grant, row, approved, key, observation):
    content, receipt = verify_result(authority, grant, (row[1], decode(row[2])))
    if ledger_key(authority) is not None:
        ack = db.execute("SELECT acknowledgment FROM ledger_acks WHERE tenant=? AND operation=?", key).fetchone()
        if ack is None:
            raise ValueError("missing durable ledger acknowledgment")
        verify_ack(authority, grant, receipt, approved[0], decode(ack[0]), observation=observation)
    return content


def run(path, authority, allowed, principals, grant_private, token, request, transport,
        *, policy=None, ledger_transport=None, monitor_transport=None):
    """Return bytes only after durable acknowledgment; errors leave reservation pending."""
    request = validate_request(request)
    if (identity(authority["deployment"], public_key(grant_private),
                 bytes.fromhex(authority["receipt_public"]), allowed,
                 registry_sha256=authority.get("registry_sha256"),
                 resource_map_digest=authority.get("resource_map_digest"),
                 policy_digest=authority.get("policy_digest"),
                 ledger_public=ledger_key(authority), **monitor_binding(authority), **approval_binding(authority)) != authority):
        raise ValueError("coordinator authority mismatch")
    if (ledger_key(authority) is None) != (ledger_transport is None):
        raise ValueError("ledger transport must match pinned authority")
    if type(token) is not str or not token.isascii() or not 32 <= len(token) <= 256:
        raise PolicyRefusal("credential")
    token_hash = hashlib.sha256(token.encode("ascii")).digest()
    matches = [(tenant, subject) for tenant, subject, expected in principals
               if hmac.compare_digest(expected, token_hash)]
    if matches != [(request["tenant"], request["subject"])]:
        raise PolicyRefusal("credential")
    if scope(request) not in allowed:
        raise PolicyRefusal("scope")
    approved = decision(policy, allowed, request, authority.get("policy_digest"))
    grant = grant_for(authority, request)
    key = request["tenant"], request["operation"]
    encoded = canonical(grant)
    envelope = sign(grant_private, SNAPSHOT_GRANT, grant)
    with transaction(path, authority, "coordinator") as db:
        row = db.execute("SELECT grant,content,receipt FROM snapshots WHERE tenant=? AND operation=?", key).fetchone()
        if row is None:
            charge(db, key, approved, existing=False)
            observation = monitor_record(db, authority, grant, envelope, "coordinator", key, monitor_transport, existing=False)
            db.execute("INSERT INTO snapshots VALUES(?,?,?,NULL,NULL)", (*key, encoded))
        else:
            if row[0] != encoded:
                raise ValueError("conflicting snapshot operation")
            charge(db, key, approved, existing=True)
            observation = monitor_record(db, authority, grant, envelope, "coordinator", key, monitor_transport, existing=True)
            if row[1] is not None:
                return committed_content(db, authority, grant, row, approved, key, observation)
    result = transport(envelope)
    content, receipt = verify_result(authority, grant, result)
    ack = None
    if ledger_transport is not None:
        response = (ledger_transport(envelope, receipt, observation) if observation is not None
                    else ledger_transport(envelope, receipt))
        ack = verify_ack(authority, grant, receipt, approved[0], response, observation=observation)
    with transaction(path, authority, "coordinator") as db:
        row = db.execute("SELECT grant,content,receipt FROM snapshots WHERE tenant=? AND operation=?", key).fetchone()
        if row is None or row[0] != encoded:
            raise ValueError("missing or conflicting reservation")
        charge(db, key, approved, existing=True)
        stored_observation = monitor_record(db, authority, grant, envelope, "coordinator", key, monitor_transport, existing=True)
        if stored_observation != observation:
            raise ValueError("coordinator observation changed during execution")
        if row[1] is not None:
            return committed_content(db, authority, grant, row, approved, key, observation)
        if ack is not None:
            db.execute("INSERT INTO ledger_acks VALUES(?,?,?)", (*key, canonical(ack)))
        db.execute("UPDATE snapshots SET content=?,receipt=? WHERE tenant=? AND operation=?",
                   (content, canonical(receipt), *key))
    return content
