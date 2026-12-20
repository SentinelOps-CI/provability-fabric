# SPDX-License-Identifier: Apache-2.0
"""Ed25519 reference envelope using the installed OpenSSL 3 executable.

Key provisioning and OS access controls are outside this module. No private
key is copied into the peer role's configuration.
"""
import re
import subprocess
import tempfile
from pathlib import Path

from .effect_protocol import canonical, digest, valid_request, ID, MAX_MESSAGE

ED25519_SPKI = bytes.fromhex("302a300506032b6570032100")
GRANT = b"pf-reference-ed25519-grant-v2"
RECEIPT = b"pf-reference-ed25519-receipt-v2"
SNAPSHOT_GRANT = b"pf-reference-snapshot-grant-v1"
SNAPSHOT_RECEIPT = b"pf-reference-snapshot-receipt-v1"
SNAPSHOT_LEDGER_ACK = b"pf-reference-snapshot-ledger-ack-v1"
SNAPSHOT_OBSERVATION = b"pf-reference-snapshot-observation-v1"
SNAPSHOT_MONITOR_REFUSAL = b"pf-reference-snapshot-monitor-refusal-v1"


def openssl(args):
    result = subprocess.run(["openssl", *args], capture_output=True, timeout=10,
                            stdin=subprocess.DEVNULL)
    if result.returncode:
        raise ValueError("OpenSSL operation refused")
    return result.stdout


def public_key(private_path):
    data = openssl(["pkey", "-in", str(private_path), "-pubout", "-outform", "DER"])
    validate_public(data)
    return data


def validate_public(data):
    if not isinstance(data, bytes) or len(data) != 44 or not data.startswith(ED25519_SPKI):
        raise ValueError("Ed25519 public key required")
    return data


def binding(deployment, grant_public, receipt_public):
    if not isinstance(deployment, str) or not ID.fullmatch(deployment):
        raise ValueError("invalid deployment identity")
    validate_public(grant_public)
    validate_public(receipt_public)
    if grant_public == receipt_public:
        raise ValueError("distinct signing authorities required")
    return {"deployment": deployment, "grant_public": grant_public.hex(),
            "receipt_public": receipt_public.hex()}


def signed_bytes(domain, payload):
    if domain not in (GRANT, RECEIPT, SNAPSHOT_GRANT, SNAPSHOT_RECEIPT, SNAPSHOT_LEDGER_ACK, SNAPSHOT_OBSERVATION, SNAPSHOT_MONITOR_REFUSAL):
        raise ValueError("invalid signature domain")
    data = domain + b"\0" + canonical(payload)
    if len(data) > MAX_MESSAGE:
        raise ValueError("oversized signed message")
    return data


def sign(private_path, domain, payload):
    public_key(private_path)
    with tempfile.TemporaryDirectory() as directory:
        msg = Path(directory)/"message"
        msg.write_bytes(signed_bytes(domain,payload))
        signature = openssl(["pkeyutl","-sign","-rawin","-inkey",str(private_path),"-in",str(msg)])
    if len(signature) != 64:
        raise ValueError("invalid signature size")
    return {"payload":payload,"signature":signature.hex()}


def verify(public, domain, envelope):
    validate_public(public)
    if not isinstance(envelope, dict) or set(envelope) != {"payload","signature"}:
        raise ValueError("invalid signed envelope")
    signature = envelope["signature"]
    if not isinstance(signature,str) or not re.fullmatch("[0-9a-f]{128}",signature):
        raise ValueError("invalid Ed25519 signature encoding")
    with tempfile.TemporaryDirectory() as directory:
        d=Path(directory)
        (d/"public").write_bytes(public)
        (d/"message").write_bytes(signed_bytes(domain,envelope["payload"]))
        (d/"signature").write_bytes(bytes.fromhex(signature))
        openssl(["pkeyutl","-verify","-rawin","-pubin","-keyform","DER","-inkey",str(d/"public"),
                 "-in",str(d/"message"),"-sigfile",str(d/"signature")])
    return envelope["payload"]


def grant_payload(identity, request):
    if not valid_request(request):
        raise ValueError("invalid request")
    return {"authority":digest(identity),"request":request}


def receipt_payload(grant):
    return {"grant_digest":digest(grant),"status":"committed"}
