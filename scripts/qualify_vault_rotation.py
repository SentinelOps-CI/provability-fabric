#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the built proxy against ephemeral TLS Vault Transit and PostgreSQL.

Run as a non-root user on an isolated Linux test host with TCP 8082 and 9090 free,
Vault, initdb and pg_ctl on PATH, Python 3.11+ and cryptography installed.
All grants, credentials, signing keys and databases are disposable.
"""
import base64
import contextlib
import datetime
import hashlib
import json
import os
import pathlib
import secrets
import socket
import ssl
import subprocess
import tempfile
import time
import urllib.error
import urllib.request

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

from test_egress_signing import b64, launch, read_metrics, serve, watcher_settings


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


@contextlib.contextmanager
def database(work, env):
    data = work / "pg"
    port = free_port()
    password = secrets.token_hex(24)
    subprocess.run(
        ["initdb", "-D", data, "-U", "postgres", "--no-locale", "-E", "UTF8",
         "--auth-local=peer", "--auth-host=scram-sha-256", "--pwfile=/dev/stdin"],
        input=password + "\n", text=True, env=env, check=True, stdout=subprocess.DEVNULL,
    )
    with (data / "postgresql.conf").open("a") as conf:
        conf.write(f"\nlisten_addresses = '127.0.0.1'\nport = {port}\nunix_socket_directories = ''\n")
    ctl = ["pg_ctl", "-D", data, "-w"]
    subprocess.run([*ctl, "-l", work / "postgres.log", "start"], check=True, env=env)
    try:
        yield f"postgres://postgres:{password}@127.0.0.1:{port}/postgres"
    finally:
        subprocess.run([*ctl, "-m", "fast", "stop"], check=True, env=env)


@contextlib.contextmanager
def vault(work, env):
    root = secrets.token_hex(24)
    address = f"127.0.0.1:{free_port()}"
    origin = f"https://{address}"
    ca = work / "vault-ca.pem"
    cmd = ["vault", "server", "-dev", "-dev-tls", "-dev-no-store-token",
           f"-dev-tls-cert-dir={work}", f"-dev-listen-address={address}"]
    with subprocess.Popen(cmd, env={**env, "VAULT_DEV_ROOT_TOKEN_ID": root},
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as server:
        try:
            deadline = time.monotonic() + 40
            while server.poll() is None and time.monotonic() < deadline:
                if ca.exists():
                    try:
                        ctx = ssl.create_default_context(cafile=str(ca))
                        client = urllib.request.build_opener(
                            urllib.request.ProxyHandler({}), urllib.request.HTTPSHandler(context=ctx))
                        with client.open(origin + "/v1/sys/health", timeout=2) as resp:
                            if resp.status == 200:
                                break
                    except (urllib.error.URLError, ssl.SSLError):
                        pass
                time.sleep(0.2)
            else:
                raise RuntimeError("local TLS Vault did not start")

            def api(path, body=None):
                req = urllib.request.Request(origin + "/v1/" + path,
                                             headers={"X-Vault-Token": root, "Content-Type": "application/json"},
                                             data=None if body is None else json.dumps(body).encode())
                with client.open(req, timeout=10) as response:
                    return json.loads(response.read() or b"{}")

            api("sys/audit/file", {"type": "file", "options": {"file_path": str(work / "audit.jsonl")}})
            api("sys/mounts/transit", {"type": "transit"})
            api("transit/keys/fixture", {"type": "ed25519"})
            api("sys/policies/acl/signer", {
                "policy": 'path "transit/sign/fixture" { capabilities = ["update"] }'})
            token = api("auth/token/create", {"policies": ["signer"], "no_default_policy": True,
                                              "ttl": "5m"})["auth"]["client_token"]
            yield api, {"VAULT_URL": origin, "VAULT_TOKEN": token, "SSL_CERT_FILE": str(ca)}
        finally:
            server.terminate()
            try:
                server.wait(timeout=10)
            except subprocess.TimeoutExpired:
                server.kill()


def request(issuer, payload):
    timestamp = datetime.datetime.now(datetime.timezone.utc).isoformat()
    token = json.dumps({
        "audience": "provability-fabric/kms/sign/v1", "pod_identity": "fixture-pod",
        "policy_hash": "policy", "key_id": "fixture", "timestamp": timestamp,
        "data_sha256": hashlib.sha256(payload.encode()).hexdigest(),
    }, separators=(",", ":"))
    envelope = {"token": token, "signature": b64(issuer.sign(token.encode())),
                "timestamp": timestamp, "pod_identity": "fixture-pod", "policy_hash": "policy"}
    return json.dumps({"operation": "sign", "key_id": "fixture", "data": payload,
                       "attestation_token": envelope}).encode()


def sign(body, expected):
    client = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    req = urllib.request.Request("http://127.0.0.1:8082/kms/sign", data=body,
                                 headers={"Content-Type": "application/json"})
    try:
        with client.open(req, timeout=10) as response:
            if response.status != expected:
                raise RuntimeError(f"expected {expected}, got {response.status}")
            return json.load(response)["result"]
    except urllib.error.HTTPError as error:
        if error.code != expected:
            raise
        return None


def public_key(api, version):
    metadata = api("transit/keys/fixture")["data"]
    if metadata["latest_version"] != version:
        raise RuntimeError("unexpected key version")
    raw = metadata["keys"][str(version)]["public_key"]
    return Ed25519PublicKey.from_public_bytes(base64.b64decode(raw, validate=True))


def verify(key, version, result, payload):
    prefix, number, raw = result.split(":")
    if (prefix, number) != ("vault", f"v{version}"):
        raise RuntimeError("wrong Vault signature version")
    signature = base64.b64decode(raw, validate=True)
    key.verify(signature, payload.encode())
    return signature


def watcher_phase(work, binary, issuer, pin, phase, expected):
    """Exercise one real watcher process against the live local proxy and Transit key."""
    grants = []

    def authorize(path, claims):
        allowed = {"audience": "provability-fabric/kms/sign/v1", "key_id": "fixture",
                   "pod_identity": "fixture-pod", "policy_hash": "policy"}
        if path != "/grant" or any(claims.get(k) != v for k, v in allowed.items()):
            raise ValueError("unexpected watcher grant request")
        grants.append(claims["data_sha256"])
        claims["timestamp"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        token = json.dumps(claims, separators=(",", ":"))
        return {"token": token, "signature": b64(issuer.sign(token.encode()))}

    actions = work / f"{phase}.jsonl"
    actions.write_text(json.dumps({"action": phase}) + "\n")
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    with serve(authorize) as origin, tempfile.TemporaryFile() as logs:
        settings = watcher_settings(work, actions, origin, "fixture", pin)
        with launch(binary, settings, 9090, output=logs) as child:
            deadline = time.monotonic() + 30
            while child.poll() is None and time.monotonic() < deadline:
                metrics = read_metrics(opener)
                counts = (int(metrics["cert_issuance_total_total"]),
                          int(metrics["cert_issuance_failures_total_total"]))
                if sum(counts):
                    break
                time.sleep(0.1)
            else:
                raise RuntimeError(f"{phase}: no watcher decision")
            if counts != expected or len(grants) != 1:
                raise RuntimeError(f"{phase}: unexpected counters {counts}, grants {len(grants)}")
        if expected == (0, 1):
            logs.seek(0)
            if b"signature error" not in logs.read():
                raise RuntimeError("stale pin was not rejected by signature verification")
    print(f"Watcher {phase} issued={counts[0]} rejected={counts[1]}")


def run(work):
    env = {"HOME": str(work), "PATH": os.environ["PATH"]}
    binary = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "debug/kms-proxy"
    watcher = binary.with_name("sidecar-watcher")
    issuer = Ed25519PrivateKey.generate()
    with database(work, env) as url, vault(work, env) as (api, provider):
        settings = {**env, **provider, "KMS_REPLAY_DATABASE_URL": url,
                    "KMS_ISSUER_PUBLIC_KEY_HEX": issuer.public_key().public_bytes(
                        Encoding.Raw, PublicFormat.Raw).hex(),
                    "KMS_POD_IDENTITY": "fixture-pod", "KMS_POLICY_HASH": "policy", "KMS_KEY_ID": "fixture"}
        subprocess.run([binary, "--init-replay-db"], env=settings, timeout=10, check=True)
        old = public_key(api, 1)
        with launch(binary, settings, 8082):
            watcher_phase(work, watcher, issuer, old, "original", (1, 0))
            first = request(issuer, "before")
            verify(old, 1, sign(first, 200), "before")
            sign(first, 409)
        api("transit/keys/fixture/rotate", {})
        new = public_key(api, 2)
        with launch(binary, settings, 8082):
            sign(first, 409)
            second = request(issuer, "after")
            signature = verify(new, 2, sign(second, 200), "after")
            try:
                old.verify(signature, b"after")
            except InvalidSignature:
                pass
            else:
                raise RuntimeError("old key accepted the rotated signature")
            sign(second, 409)
            watcher_phase(work, watcher, issuer, old, "stale", (0, 1))
            watcher_phase(work, watcher, issuer, new, "updated", (1, 0))
        entries = [json.loads(line) for line in (work / "audit.jsonl").read_text().splitlines()]
        calls = [e["request"]["id"] for e in entries if e["type"] == "request"
                 and e["request"]["path"] == "transit/sign/fixture"]
        responses = [e["request"]["id"] for e in entries if e["type"] == "response"
                     and e["request"]["path"] == "transit/sign/fixture" and not e.get("error")]
        if len(calls) != 5 or len(set(calls)) != 5 or sorted(calls) != sorted(responses):
            raise RuntimeError("expected five matched Transit signing requests and responses")
        print("Vault Transit verified v1 and v2, rejected the stale key, "
              "denied three replays across restart and audited exactly five signing calls")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="/tmp") as directory:
        run(pathlib.Path(directory))
