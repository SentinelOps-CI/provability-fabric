# SPDX-License-Identifier: Apache-2.0
"""Disposable append-only PostgreSQL ledger, separate TLS/TCP process.

Only paired signed authority and actuator commitments are accepted. The
actuator is trusted to report the effect; this is not an independent sensor
or a production ledger endpoint. SQL credentials and signing key are
provisioned independently of the coordinator and actuator.
"""
from pathlib import Path
import socket
import ssl
import subprocess
import sys
import time

import psycopg2

from .bound_snapshot import MAX_CONTENT, grant_for, identity, ledger_key, scope, validate_request
from .effect_protocol import canonical, decode, digest, MAX_MESSAGE
from .signed_protocol import SNAPSHOT_GRANT, SNAPSHOT_RECEIPT, SNAPSHOT_LEDGER_ACK, public_key, sign, verify
from .snapshot_ledger_protocol import ack_payload
from .kernel_approval import approval_binding
from .snapshot_monitor_protocol import monitor_binding, validate_config, verify_observation
from .snapshot_policy import decision, validate_policy
from .snapshot_socket import read_frame, write_frame

SCHEMA = """
CREATE SCHEMA pf_snapshot_ledger;
CREATE TABLE pf_snapshot_ledger.identity(
    singleton boolean PRIMARY KEY CHECK(singleton),
    authority bytea NOT NULL
);
CREATE TABLE pf_snapshot_ledger.entries(
    tenant text NOT NULL, operation text NOT NULL,
    grant_envelope bytea NOT NULL, receipt_envelope bytea NOT NULL,
    coordinator_observation bytea NOT NULL,
    cost bigint NOT NULL CHECK(cost BETWEEN 1 AND 1000000000000),
    PRIMARY KEY(tenant, operation)
);
"""


def connect(dsn):
    return psycopg2.connect(dsn, connect_timeout=5,
                            options="-c statement_timeout=10000 -c lock_timeout=5000")


def check_store(cursor, authority):
    cursor.execute("SELECT authority FROM pf_snapshot_ledger.identity WHERE singleton")
    rows = cursor.fetchall()
    if len(rows) != 1 or bytes(rows[0][0]) != canonical(authority):
        raise ValueError("ledger store authority mismatch")


def check_role(cursor):
    cursor.execute("""
        SELECT NOT r.rolsuper AND NOT r.rolbypassrls AND NOT r.rolcreaterole
            AND NOT r.rolcreatedb AND NOT r.rolreplication
            AND NOT EXISTS (SELECT 1 FROM pg_auth_members WHERE member=r.oid)
        FROM pg_roles r WHERE rolname=current_user
    """)
    if cursor.fetchone() != (True,):
        raise ValueError("privileged ledger role")
    cursor.execute("""
        SELECT count(*)=2 AND bool_and(NOT pg_has_role(c.relowner,'MEMBER')
            AND has_table_privilege(c.oid,'SELECT')
            AND NOT has_table_privilege(c.oid,'UPDATE,DELETE,TRUNCATE,TRIGGER')
            AND NOT has_any_column_privilege(c.oid,'UPDATE'))
        FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
        WHERE n.nspname='pf_snapshot_ledger' AND c.relname IN ('identity','entries')
    """)
    if cursor.fetchone() != (True,):
        raise ValueError("ledger role owns or can mutate tables")
    cursor.execute("""
        SELECT has_table_privilege('pf_snapshot_ledger.entries','INSERT')
            AND NOT has_any_column_privilege('pf_snapshot_ledger.identity','INSERT')
            AND NOT has_schema_privilege('pf_snapshot_ledger','CREATE')
            AND NOT pg_has_role((SELECT datdba FROM pg_database WHERE datname=current_database()),'MEMBER')
            AND NOT pg_has_role((SELECT nspowner FROM pg_namespace WHERE nspname='pf_snapshot_ledger'),'MEMBER')
    """)
    if cursor.fetchone() != (True,):
        raise ValueError("ledger role grants mismatch")


def check_monitor_config(authority, config):
    enabled = "monitor_public" in authority
    if enabled:
        if digest(validate_config(config)) != authority["monitor_config_digest"]:
            raise ValueError("ledger monitor configuration mismatch")
    elif config is not None:
        raise ValueError("unexpected ledger monitor configuration")
    return enabled


def validate_pair(authority, allowed, policy, pair, monitor_config=None):
    enabled = check_monitor_config(authority, monitor_config)
    expected_pair = {"grant", "receipt"} | ({"coordinator_observation"} if enabled else set())
    if type(pair) is not dict or set(pair) != expected_pair:
        raise ValueError("invalid ledger pair")
    grant = verify(bytes.fromhex(authority["grant_public"]), SNAPSHOT_GRANT, pair["grant"])
    if type(grant) is not dict or set(grant) != {"authority", "request"}:
        raise ValueError("invalid ledger grant")
    request = validate_request(grant["request"])
    if grant != grant_for(authority, request) or scope(request) not in allowed:
        raise PermissionError("ledger scope refused")
    receipt = verify(bytes.fromhex(authority["receipt_public"]), SNAPSHOT_RECEIPT, pair["receipt"])
    expected_receipt = {"grant_digest", "sha256", "size", "status"} | ({"actuator_observation"} if enabled else set())
    if (type(receipt) is not dict or set(receipt) != expected_receipt
            or receipt["grant_digest"] != digest(grant)
            or receipt["sha256"] != request["sha256"]
            or type(receipt["size"]) is not int or not 0 <= receipt["size"] <= MAX_CONTENT
            or receipt["status"] != "snapshot_committed"):
        raise ValueError("ledger receipt mismatch")
    observation = None
    if enabled:
        observation = verify_observation(authority, grant, "coordinator", pair["coordinator_observation"])
        act = verify_observation(authority, grant, "actuator", receipt["actuator_observation"])
        co, ac = observation["payload"], act["payload"]
        for item in (co, ac):
            if (item["epoch"] != monitor_config["epoch"] or item["limit"] != monitor_config["limit"]
                    or not 0 <= item["issued_at"] - item["source_time"] <= monitor_config["max_age_seconds"]
                    or item["issued_at"] > int(time.time())):
                raise PermissionError("ledger observation violates pinned policy")
        if co["nonce"] == ac["nonce"] or co["issued_at"] > ac["issued_at"]:
            raise PermissionError("ledger observation order or challenge mismatch")
    approved = decision(policy, allowed, request, authority["policy_digest"])
    return grant, request, approved, observation


def record(dsn, authority, allowed, policy, pair, monitor_config=None):
    grant, request, (cost, budget), observation = validate_pair(authority, allowed, policy, pair, monitor_config)
    encoded_observation = canonical(observation)
    tenant, operation = request["tenant"], request["operation"]
    encoded_grant, encoded_receipt = canonical(pair["grant"]), canonical(pair["receipt"])
    # Serialize account admission among cooperating ledger processes. The
    # advisory lock is database-local; collisions only add serialization.
    lock_id = int.from_bytes(bytes.fromhex(digest([digest(authority), tenant]))[:8], "big", signed=True)
    db = connect(dsn)
    try:
        with db:
            with db.cursor() as cursor:
                cursor.execute("SET TRANSACTION ISOLATION LEVEL READ COMMITTED")
                cursor.execute("SET LOCAL synchronous_commit=on")
                check_role(cursor)
                check_store(cursor, authority)
                cursor.execute("SELECT pg_advisory_xact_lock(%s)", (lock_id,))
                cursor.execute("""SELECT grant_envelope,receipt_envelope,cost,coordinator_observation
                    FROM pf_snapshot_ledger.entries WHERE tenant=%s AND operation=%s""",
                    (tenant, operation))
                previous = cursor.fetchone()
                cursor.execute("SELECT COALESCE(SUM(cost),0) FROM pf_snapshot_ledger.entries WHERE tenant=%s", (tenant,))
                used = int(cursor.fetchone()[0])
                if not 0 <= used <= budget:
                    raise ValueError("inconsistent ledger budget")
                if previous is not None:
                    if (bytes(previous[0]), bytes(previous[1]), previous[2], bytes(previous[3])) != (encoded_grant, encoded_receipt, cost, encoded_observation):
                        raise ValueError("conflicting ledger operation")
                else:
                    if cost > budget - used:
                        raise PermissionError("ledger budget refused")
                    cursor.execute("""INSERT INTO pf_snapshot_ledger.entries
                        (tenant,operation,grant_envelope,receipt_envelope,cost,coordinator_observation) VALUES(%s,%s,%s,%s,%s,%s)""",
                        (tenant, operation, encoded_grant, encoded_receipt, cost, encoded_observation))
        # The transaction context has successfully committed before this
        # payload is returned to the signer.
        return ack_payload(authority, grant, pair["receipt"], cost, observation=observation)
    finally:
        db.close()


def serve(cfg):
    authority = cfg["authority"]
    allowed = tuple(map(tuple, cfg["allowed"]))
    policy = cfg["policy"]
    private = Path(cfg["ledger_private"])
    if identity(authority["deployment"], bytes.fromhex(authority["grant_public"]),
                bytes.fromhex(authority["receipt_public"]), allowed,
                registry_sha256=authority["registry_sha256"], resource_map_digest=authority["resource_map_digest"],
                policy_digest=authority["policy_digest"], ledger_public=public_key(private),
                **monitor_binding(authority), **approval_binding(authority)) != authority:
        raise ValueError("ledger authority mismatch")
    validate_policy(policy, allowed)
    if digest(policy) != authority["policy_digest"] or ledger_key(authority) is None:
        raise ValueError("ledger policy mismatch")
    monitor_config = cfg.get("monitor_config")
    check_monitor_config(authority, monitor_config)
    dsn = cfg["dsn"]
    db = connect(dsn)
    try:
        with db:
            with db.cursor() as cursor:
                check_role(cursor)
                check_store(cursor, authority)
    finally:
        db.close()
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.minimum_version = ssl.TLSVersion.TLSv1_2
    context.load_cert_chain(cfg["tls_cert"], cfg["tls_key"])
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(8)
        with Path(cfg["ready"]).open("x") as ready:
            ready.write(str(listener.getsockname()[1]))
        while True:
            raw, _ = listener.accept()
            with raw:
                try:
                    raw.settimeout(5)
                    with context.wrap_socket(raw, server_side=True) as peer:
                        pair = decode(read_frame(peer, MAX_MESSAGE, time.monotonic() + 5))
                        if public_key(private) != ledger_key(authority):
                            raise ValueError("ledger signing key changed")
                        payload = record(dsn, authority, allowed, policy, pair, monitor_config)
                        ack = sign(private, SNAPSHOT_LEDGER_ACK, payload)
                        write_frame(peer, canonical(ack), MAX_MESSAGE)
                except (OSError, ValueError, KeyError, TypeError, RecursionError,
                        psycopg2.Error, subprocess.SubprocessError):
                    # Refuse without returning untrusted diagnostics or content.
                    continue


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(2)
    serve(decode(Path(sys.argv[1]).read_bytes()))
