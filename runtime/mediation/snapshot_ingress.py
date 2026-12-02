# SPDX-License-Identifier: Apache-2.0
"""Authenticated Linux snapshot ingress service.

One bounded request per connection, no caller-selected effect path, authority
configuration, or policy facts. A successful response follows the coordinator's
verified durable ledger acknowledgment. Unknown failures never become denials.
"""
import hashlib
import os
from pathlib import Path
import re
import socket
import sqlite3
import stat
import subprocess
import sys
import time

from .bound_snapshot import MAX_CONTENT, grant_for, identity, ledger_key, run, transaction, validate_request, verify_result
from .effect_protocol import ID, MAX_MESSAGE, canonical, decode, digest
from .signed_protocol import public_key
from .snapshot_ledger_transport import exchange as ledger_exchange
from .snapshot_monitor import exchange as monitor_exchange
from .kernel_approval import approval_binding
from .snapshot_monitor_protocol import monitor_binding
from .snapshot_policy import decision, validate_policy
from .snapshot_ledger_protocol import verify_ack
from .snapshot_monitor_protocol import verify_observation
from .snapshot_refusal import LIVE_REASONS, PolicyRefusal, REASONS
from .snapshot_socket import check_peer, exchange as actuator_exchange, read_frame, write_frame
from .signed_socket import PEER

CONTRACT = "pf-snapshot-ingress-v2"
CONFIG_FIELDS = {"authority", "allowed", "policy", "store", "grant_private", "principals",
                 "socket", "actuator_uid", "monitor_socket", "monitor_uid",
                 "ledger_port", "ledger_ca", "ingress_socket", "peer_principals"}
HEX = re.compile(r"[0-9a-f]{64}\Z")


def read_config(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    with os.fdopen(fd, "rb") as stream:
        st = os.fstat(stream.fileno())
        if not stat.S_ISREG(st.st_mode) or st.st_uid != 0 or st.st_mode & 0o027:
            raise PermissionError("configuration must be a root-owned private regular file")
        return decode(stream.read(MAX_MESSAGE + 1))


def validate_config(cfg):
    if type(cfg) is not dict or set(cfg) != CONFIG_FIELDS:
        raise ValueError("invalid ingress configuration")
    if os.geteuid() == 0:
        raise PermissionError("ingress must run as an unprivileged dedicated role")
    paths = ("store","grant_private","socket","monitor_socket","ledger_ca","ingress_socket")
    if not all(type(cfg[k]) is str and Path(cfg[k]).is_absolute() and ".." not in Path(cfg[k]).parts
               for k in paths) or len({cfg[k] for k in paths}) != len(paths):
        raise ValueError("invalid or aliased ingress paths")
    roles = (os.geteuid(),cfg["actuator_uid"],cfg["monitor_uid"])
    if not all(type(uid) is int and 0 < uid < 2**31 for uid in roles) or len(set(roles)) != 3:
        raise ValueError("distinct ingress authority UIDs required")
    if type(cfg["ledger_port"]) is not int or not 1 <= cfg["ledger_port"] <= 65535:
        raise ValueError("invalid ledger port")
    authority = cfg["authority"]
    allowed = tuple(map(tuple,cfg["allowed"]))
    if ("ledger_public" not in authority or authority.get("monitor_evidence_contract") != "bound-observations-v1"
            or identity(authority["deployment"],public_key(Path(cfg["grant_private"])),
                        bytes.fromhex(authority["receipt_public"]),allowed,
                        registry_sha256=authority["registry_sha256"],resource_map_digest=authority["resource_map_digest"],
                        policy_digest=authority["policy_digest"],ledger_public=ledger_key(authority),
                        **monitor_binding(authority), **approval_binding(authority)) != authority):
        raise ValueError("all four bound authorities required")
    validate_policy(cfg["policy"],allowed)
    if digest(cfg["policy"]) != authority["policy_digest"]:
        raise ValueError("ingress policy mismatch")
    scope_principals = {(row[0],row[1]) for row in allowed}
    token_rows = cfg["principals"]
    if type(token_rows) is not list or not 1 <= len(token_rows) <= 128:
        raise ValueError("invalid token registry")
    tokens = []
    for row in token_rows:
        if (type(row) is not list or len(row) != 3 or tuple(row[:2]) not in scope_principals
                or type(row[2]) is not str or not HEX.fullmatch(row[2])):
            raise ValueError("invalid token binding")
        tokens.append((row[0],row[1],bytes.fromhex(row[2])))
    if len({row[2] for row in tokens}) != len(tokens) or {row[:2] for row in tokens} != scope_principals:
        raise ValueError("duplicate or incomplete token bindings")
    peers = {}
    if type(cfg["peer_principals"]) is not list or not 1 <= len(cfg["peer_principals"]) <= 128:
        raise ValueError("invalid peer registry")
    for row in cfg["peer_principals"]:
        if (type(row) is not list or len(row) != 3 or type(row[0]) is not int
                or not 0 < row[0] < 2**31 or row[0] in roles or row[0] in peers
                or tuple(row[1:]) not in scope_principals):
            raise ValueError("invalid peer binding")
        peers[row[0]] = tuple(row[1:])
    if set(peers.values()) != scope_principals:
        raise ValueError("incomplete peer registry")
    # Existing database only; refuse before listening on authority mismatch.
    with transaction(Path(cfg["store"]),authority,"coordinator"):
        pass
    return allowed, tuple(tokens), peers


def verify_commitment(authority, request, content, proof, expected_cost):
    """Verify historical commitment against independently pinned public authority.

    This is not a fresh health attestation. Recovered historical snapshots
    intentionally retain their original monitor observations and acknowledgment.
    """
    if type(proof) is not dict or set(proof) != {"receipt", "coordinator_observation", "ack"}:
        raise ValueError("invalid committed proof inventory")
    if type(expected_cost) is not int or not 1 <= expected_cost <= 10**12:
        raise ValueError("invalid independently provisioned cost")
    if authority.get("monitor_evidence_contract") != "bound-observations-v1":
        raise ValueError("independent monitor authority required")
    grant = grant_for(authority, request)
    observation = verify_observation(authority, grant, "coordinator", proof["coordinator_observation"])
    verify_result(authority, grant, (content, proof["receipt"]))
    verify_ack(authority, grant, proof["receipt"], expected_cost, proof["ack"], observation=observation)
    actuator = proof["receipt"]["payload"]["actuator_observation"]["payload"]
    coordinator = observation["payload"]
    if coordinator["nonce"] == actuator["nonce"] or coordinator["issued_at"] > actuator["issued_at"]:
        raise ValueError("incoherent commitment observations")
    return proof


def committed_proof(cfg, allowed, request, content):
    """Read already committed evidence; never issue a second external effect."""
    authority = cfg["authority"]
    grant = grant_for(authority, request)
    key = request["tenant"], request["operation"]
    approved = decision(cfg["policy"], allowed, request, authority["policy_digest"])
    with transaction(Path(cfg["store"]), authority, "coordinator") as db:
        row = db.execute("SELECT grant,content,receipt FROM snapshots WHERE tenant=? AND operation=?", key).fetchone()
        co = db.execute("SELECT observation FROM monitor_observations WHERE tenant=? AND operation=?", key).fetchone()
        ack = db.execute("SELECT acknowledgment FROM ledger_acks WHERE tenant=? AND operation=?", key).fetchone()
        if row is None or row[0] != canonical(grant) or row[1] != content or row[2] is None or co is None or ack is None:
            raise ValueError("incomplete durable commitment")
        proof = {"receipt": decode(row[2]), "coordinator_observation": decode(co[0]), "ack": decode(ack[0])}
        return verify_commitment(authority, request, content, proof, approved[0])


def response(status, request_digest, reason=None, content=None, proof=None):
    result = {"contract": CONTRACT, "status": status, "request_digest": request_digest}
    if status == "committed":
        if type(content) is not bytes or type(proof) is not dict:
            raise ValueError("missing committed bytes or proof")
        result |= {"sha256": hashlib.sha256(content).hexdigest(), "size": len(content),
                   "commitment": proof}
    elif reason is not None:
        result["reason"] = reason
        if proof is not None:
            if status != "denied" or reason not in LIVE_REASONS or type(proof) is not dict:
                raise ValueError("unexpected refusal proof")
            result["monitor_refusal"] = proof
    return result


def handle(cfg, allowed, tokens, peers, peer):
    _, uid, _ = PEER.unpack(peer.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, PEER.size))
    request_digest = None
    try:
        data = decode(read_frame(peer, MAX_MESSAGE, time.monotonic()+3))
        if type(data) is not dict or set(data) != {"contract","token","request"} or data["contract"] != CONTRACT:
            raise ValueError("invalid ingress envelope")
        request = validate_request(data["request"])
        request_digest = digest(request)
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        return response("invalid", None, "request"), None
    if peers.get(uid) != (request["tenant"],request["subject"]):
        return response("denied",request_digest,"credential"),None
    try:
        content = run(Path(cfg["store"]),cfg["authority"],allowed,tokens,
                      Path(cfg["grant_private"]),data["token"],request,
                      lambda grant: actuator_exchange(cfg["socket"],cfg["actuator_uid"],grant),
                      policy=cfg["policy"],
                      monitor_transport=lambda grant,nonce: monitor_exchange(cfg["monitor_socket"],cfg["monitor_uid"],grant,nonce),
                      ledger_transport=lambda grant,receipt,observation: ledger_exchange(
                          cfg["ledger_port"],cfg["ledger_ca"],grant,receipt,observation))
        proof = committed_proof(cfg, allowed, request, content)
        metadata = response("committed", request_digest, content=content, proof=proof)
        if len(canonical(metadata)) > MAX_MESSAGE:
            raise ValueError("committed proof exceeds wire bound")
        return metadata, content
    except PolicyRefusal as exc:
        if exc.reason in LIVE_REASONS and exc.proof is None:
            return response("unavailable",request_digest,"unconfirmed"),None
        return response("denied",request_digest,exc.reason,proof=exc.proof),None
    except (OSError, ValueError, TypeError, KeyError, RecursionError, sqlite3.Error, subprocess.SubprocessError):
        # A missing reply, signature failure, crash, unavailable ledger or
        # other ambiguous result is not evidence of an intentional denial.
        return response("unavailable",request_digest,"unconfirmed"),None


def serve(cfg):
    allowed,tokens,peers = validate_config(cfg)
    with socket.socket(socket.AF_UNIX,socket.SOCK_STREAM) as listener:
        # No automatic unlink of an arbitrary existing path. The operator
        # provisions a private, trusted parent and manages stale sockets.
        listener.bind(cfg["ingress_socket"])
        os.chmod(cfg["ingress_socket"],0o666)
        listener.listen(8)
        while True:
            peer,_ = listener.accept()
            with peer:
                try:
                    metadata,content = handle(cfg,allowed,tokens,peers,peer)
                    write_frame(peer,canonical(metadata),MAX_MESSAGE)
                    if content is not None:
                        write_frame(peer,content,MAX_CONTENT,allow_empty=True)
                except OSError:
                    continue


def exchange(path, coordinator_uid, data, *, authority, expected_cost):
    """Verify pinned server UID and independent commitment before returning bytes."""
    with socket.socket(socket.AF_UNIX,socket.SOCK_STREAM) as peer:
        peer.settimeout(5)
        peer.connect(str(path))
        check_peer(peer,coordinator_uid)
        write_frame(peer,canonical(data),MAX_MESSAGE)
        deadline = time.monotonic()+90
        metadata = decode(read_frame(peer,MAX_MESSAGE,deadline))
        if type(metadata) is not dict or metadata.get("contract") != CONTRACT:
            raise ValueError("invalid ingress response")
        status = metadata.get("status")
        binding = metadata.get("request_digest")
        if status == "invalid":
            if metadata != response("invalid",None,"request"):
                raise ValueError("invalid refusal response")
            return metadata,None
        request = validate_request(data["request"])
        if binding != digest(request):
            raise ValueError("unrelated ingress response")
        if status == "committed":
            content = read_frame(peer,MAX_CONTENT,deadline,allow_empty=True)
            proof = verify_commitment(authority, request, content, metadata.get("commitment"), expected_cost)
            if metadata != response("committed", binding, content=content, proof=proof):
                raise ValueError("committed content mismatch")
            return metadata,content
        if status == "denied" and metadata.get("reason") in REASONS:
            reason = metadata["reason"]
            proof = metadata.get("monitor_refusal")
            if ((reason in LIVE_REASONS) != (type(proof) is dict)
                    or metadata != response(status,binding,reason,proof=proof)):
                raise ValueError("invalid denial response")
            return metadata,None
        if status == "unavailable" and metadata == response(status,binding,"unconfirmed"):
            return metadata,None
        raise ValueError("invalid ingress outcome")


def main():
    if len(sys.argv) != 2:
        return 2
    serve(read_config(Path(sys.argv[1])))
    return 0


if __name__ == "__main__":
    sys.exit(main())
