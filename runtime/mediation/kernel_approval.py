# SPDX-License-Identifier: Apache-2.0
"""Narrow independently pinned kernel-approval profile for snapshot mediation.

The operator provisions exact public approval bytes and the plan. No request
chooses its signing authority or approval policy. The authority digest binds
this profile to all stores, grants, receipts, observations and ledger acks.
"""
import base64
import hashlib
import re
import tempfile
import time
from pathlib import Path

from .effect_protocol import ID, MAX_MESSAGE, canonical, decode, digest
from .signed_protocol import ED25519_SPKI, openssl, validate_public

DOMAIN = b"PF-KERNEL-APPROVAL-V1\0"
HEX = re.compile(r"[0-9a-f]{64}\Z")
SIGNATURE = re.compile(r"[0-9a-f]{128}\Z")
B64 = re.compile(r"[A-Za-z0-9_-]+\Z")
CLAIMS = {"contract","deployment","policy_sha256","tenant","subject",
          "plan_id","plan_sha256","issued_at","expires_at","decision"}
CONFIG = {"public","plan","envelope"}


def approval_binding(authority):
    if "kernel_approval_digest" not in authority:
        return {}
    return {"kernel_approval_digest": authority["kernel_approval_digest"]}


def _raw(encoded):
    if type(encoded) is not str or not B64.fullmatch(encoded) or len(encoded)>MAX_MESSAGE:
        raise ValueError("invalid approval byte encoding")
    data=base64.urlsafe_b64decode(encoded+"="*((-len(encoded))%4))
    if not data or len(data)>MAX_MESSAGE or base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")!=encoded:
        raise ValueError("noncanonical approval byte encoding")
    return data


def validate_binding(authority, config):
    """Reject absent or substituted approval configuration before effects."""
    pin=authority.get("kernel_approval_digest")
    if pin is None:
        if config is not None:
            raise ValueError("unbound kernel approval configuration")
        return
    if type(pin) is not str or not HEX.fullmatch(pin) or type(config) is not dict or set(config)!=CONFIG:
        raise ValueError("missing bound kernel approval")
    if len(canonical(config))>MAX_MESSAGE or digest(config)!=pin:
        raise ValueError("kernel approval configuration mismatch")


def verify_approval(authority, config, request, cost, *, fresh):
    """Verify the exact independent approval and scope; freshness for new read."""
    validate_binding(authority,config)
    if config is None:
        return
    if type(cost) is not int or not 1<=cost<=10**12:
        raise ValueError("invalid independently evaluated snapshot cost")
    pub=config["public"]
    if type(pub) is not str or not HEX.fullmatch(pub):
        raise ValueError("invalid kernel approval public key")
    public=validate_public(ED25519_SPKI+bytes.fromhex(pub))
    if any(public.hex()==authority.get(key) for key in
           ("grant_public","receipt_public","monitor_public","ledger_public")):
        raise ValueError("kernel approval authority must be separate")
    raw=_raw(config["plan"])
    envelope=config["envelope"]
    if type(envelope) is not dict or set(envelope)!={"payload","signature"}:
        raise ValueError("invalid kernel envelope")
    payload=_raw(envelope["payload"])
    signature=envelope["signature"]
    if type(signature) is not str or not SIGNATURE.fullmatch(signature):
        raise ValueError("invalid kernel signature encoding")
    with tempfile.TemporaryDirectory() as root:
        root=Path(root)
        (root/"pub").write_bytes(public)
        (root/"message").write_bytes(DOMAIN+payload)
        (root/"sig").write_bytes(bytes.fromhex(signature))
        openssl(["pkeyutl","-verify","-rawin","-pubin","-keyform","DER",
                 "-inkey",str(root/"pub"),"-in",str(root/"message"),"-sigfile",str(root/"sig")])
    claims=decode(payload)
    plan=decode(raw)
    if type(claims) is not dict or set(claims)!=CLAIMS or type(plan) is not dict:
        raise ValueError("invalid signed approval fields")
    if (claims["contract"]!="pf-kernel-approval-v1" or claims["deployment"]!=authority["deployment"]
            or claims["policy_sha256"]!=authority["policy_digest"]
            or claims["tenant"]!=request["tenant"] or claims["subject"]!=request["subject"]
            or claims["plan_sha256"]!=hashlib.sha256(raw).hexdigest()
            or type(claims["plan_id"]) is not str or not ID.fullmatch(claims["plan_id"])
            or plan.get("plan_id")!=claims["plan_id"] or plan.get("tenant")!=request["tenant"]
            or "tenant_id" in plan or type(plan.get("subject")) is not dict
            or plan["subject"]!={"id":request["subject"],"caps":["snapshot"]}
            or plan.get("allowed_operations")!=["snapshot"]):
        raise ValueError("kernel approval principal or plan binding mismatch")
    channels=plan.get("input_channels")
    if type(channels) is not dict or type(channels.get("system")) is not dict or type(channels.get("user")) is not dict:
        raise ValueError("invalid kernel input channel binding")
    system=channels["system"]
    if (system.get("policy_hash")!=authority["policy_digest"] or type(system.get("hash")) is not str
            or not HEX.fullmatch(system["hash"]) or system["hash"]!=plan.get("system_prompt_hash")
            or channels["user"].get("quoted") is not True
            or channels.get("retrieved") not in (None,[]) or channels.get("file") not in (None,[])):
        raise ValueError("kernel approval policy binding mismatch")
    steps=plan.get("steps")
    args={k:request[k] for k in ("resource","operation","sha256")}
    if (type(steps) is not list or len(steps)!=1 or type(steps[0]) is not dict
            or steps[0].get("tool")!="snapshot" or steps[0].get("args")!=args
            or steps[0].get("caps_required")!=["snapshot"]
            or steps[0].get("labels_in") not in (None,[]) or steps[0].get("labels_out") not in (None,[])
            or steps[0].get("receipts") not in (None,[])):
        raise ValueError("kernel approval step binding mismatch")
    constraints=plan.get("constraints")
    if (type(constraints) is not dict or type(constraints.get("budget")) is not int
            or not cost<=constraints["budget"]<=10**12 or constraints.get("pii") is not False
            or type(constraints.get("dp_epsilon")) not in (int,float) or constraints["dp_epsilon"]!=0
            or any(type(constraints.get(name,0)) not in (int,float) or constraints.get(name,0)!=0
                   for name in ("dp_delta","latency_max","max_tokens","max_retrieval_results"))):
        raise ValueError("kernel approval cost mismatch")
    decision=claims["decision"]
    if (type(decision) is not dict or set(decision)!={"approved_steps","reason","valid","errors","warnings"}
            or decision["valid"] is not True or decision["errors"] not in (None,[])
            or type(decision["reason"]) is not str):
        raise ValueError("kernel decision not approved")
    approved=decision["approved_steps"]
    if (type(approved) is not list or len(approved)!=1 or type(approved[0]) is not dict
            or set(approved[0]) not in ({"step_index","tool","args"},{"step_index","tool","args","receipts"})
            or type(approved[0]["step_index"]) is not int or approved[0]["step_index"]!=0
            or approved[0]["tool"]!="snapshot" or approved[0]["args"]!=args
            or approved[0].get("receipts") not in (None,[])):
        raise ValueError("kernel decision step mismatch")
    issued,expiry=claims["issued_at"],claims["expires_at"]
    if (type(issued) is not int or type(expiry) is not int or not 0<issued<expiry
            or expiry-issued>300 or issued>int(time.time())):
        raise ValueError("invalid kernel approval chronology")
    if fresh and not issued<=int(time.time())<expiry:
        raise ValueError("kernel approval expired")
    return claims
