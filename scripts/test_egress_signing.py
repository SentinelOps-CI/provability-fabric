#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise the built watcher and signing proxy with disposable local services.

Run on an isolated Linux test host with ports 8082 and 9090 free. Requires
Python 3.11+, cryptography, OpenSSL, psql and a fresh loopback PostgreSQL database.
"""
import base64
import contextlib
import datetime
import hashlib
import json
import os
import pathlib
import socket
import ssl
import subprocess
import tempfile
import threading
import time
import urllib.parse
import urllib.request
from http.server import BaseHTTPRequestHandler, HTTPServer

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat


def b64(data):
    return base64.b64encode(data).decode("ascii")


@contextlib.contextmanager
def serve(handler, tls=None):
    class Service(BaseHTTPRequestHandler):
        def do_POST(self):
            try:
                request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                response = json.dumps(handler(self.path, request)).encode()
            except Exception:
                self.send_error(400)
                raise
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.end_headers()
            self.wfile.write(response)

    with HTTPServer(("127.0.0.1", 0), Service) as server:
        if tls:
            server.socket = tls.wrap_socket(server.socket, server_side=True)
        worker = threading.Thread(target=server.serve_forever, daemon=True)
        worker.start()
        try:
            yield f"{'https' if tls else 'http'}://127.0.0.1:{server.server_port}"
        finally:
            server.shutdown()
            worker.join()


@contextlib.contextmanager
def launch(binary, environment, port, *, output=None):
    with subprocess.Popen([binary], env=environment, stdout=output, stderr=output) as child:
        try:
            deadline = time.monotonic() + 30
            while child.poll() is None and time.monotonic() < deadline:
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=1):
                        break
                except OSError:
                    time.sleep(0.1)
            else:
                raise RuntimeError(f"{binary} did not start")
            yield child
        finally:
            child.terminate()
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                child.kill()


def read_metrics(opener):
    with opener.open("http://127.0.0.1:9090/metrics", timeout=5) as response:
        return dict(line.split() for line in response.read().decode().splitlines()
                    if line.startswith(("cert_issuance_", "privacy_violations_")))


def watcher_settings(work, actions, issuer_url, key_id, public_key):
    """Start with an explicit fixture environment. The watcher only receives the public pin."""
    return {
        "HOME": str(work), "PATH": os.environ["PATH"], "PORT": "0",
        "LEDGER_URL": "", "LOG_FILE": str(actions), "PF_PROFILE": "production",
        "KMS_POD_IDENTITY": "fixture-pod", "KMS_PROXY_URL": "http://127.0.0.1:8082",
        "KMS_GRANT_URL": issuer_url + "/grant", "SIGNING_KEY_ID": key_id,
        "KMS_SIGNING_PUBLIC_KEY_B64": b64(public_key.public_bytes(Encoding.Raw, PublicFormat.Raw)),
        "POLICY_HASH": "policy", "PLAN_HASH": "plan", "RESOURCE_ID": "fixture",
        "AUTOMATA_HASH": "automata", "LABELER_HASH": "labeler", "NI_MONITOR_HASH": "ni",
        "TENANT_ID": "tenant", "SPEC_SIG": "spec", "RUST_LOG": "warn",
    }


def check_profiles(binary, watcher, opener):
    """The local demo observes without signing and still enforces budgets."""
    demo = {k: v for k, v in watcher.items() if not k.startswith("KMS_") and k != "SIGNING_KEY_ID"}
    demo["PF_PROFILE"] = "demo"
    for overrides in ({"PF_PROFILE": "production"}, {"PF_PROFILE": "unknown"},
                      {"SIGNING_KEY_ID": "incomplete"}):
        result = subprocess.run([binary], env=demo | overrides, capture_output=True,
                                text=True, timeout=10, check=False)
        if result.returncode == 0 or "missing KMS_SIGNING_PUBLIC_KEY_B64" not in result.stderr:
            raise RuntimeError(f"expected missing signing configuration error for {overrides}")
    with launch(binary, demo, 9090):
        deadline = time.monotonic() + 15
        while True:
            metrics = read_metrics(opener)
            if metrics.get("privacy_violations_total_total") == "2":
                break
            if time.monotonic() >= deadline:
                raise RuntimeError(f"demo did not reject both privacy charges: {metrics}")
            time.sleep(0.1)
        if metrics.get("cert_issuance_total_total") != "0":
            raise RuntimeError(f"unexpected unsigned demo issuance: {metrics}")
    print("Demo observed without issuance, privacy enforced, missing signing configuration rejected")


def run(work):
    database = os.environ["PF_TEST_KMS_FLOW_URL"]
    endpoint = urllib.parse.urlsplit(database)
    if endpoint.hostname != "127.0.0.1" or endpoint.path != "/pf_kms_flow" or endpoint.query:
        raise ValueError("use a disposable loopback pf_kms_flow database")
    issuer = Ed25519PrivateKey.generate()
    provider = Ed25519PrivateKey.generate()
    wrong_key = Ed25519PrivateKey.generate()
    requests, payloads = [], []
    cert, key = work / "tls.crt", work / "tls.key"
    subprocess.run([
        "openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1",
        "-subj", "/CN=localhost", "-addext", "subjectAltName=IP:127.0.0.1",
        "-keyout", key, "-out", cert,
    ], check=True, stderr=subprocess.PIPE)
    tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    tls.load_cert_chain(cert, key)

    def issue(path, claims):
        if path != "/grant" or claims["audience"] != "provability-fabric/kms/sign/v1":
            raise ValueError("unexpected grant request")
        requests.append(claims["data_sha256"])
        claims["timestamp"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        token = json.dumps(claims, separators=(",", ":"))
        return {"token": token, "signature": b64(issuer.sign(token.encode()))}

    def sign(path, request):
        if path != "/sign" or request["key_id"] != "test-key":
            raise ValueError("unexpected provider request")
        message = base64.b64decode(request["message"], validate=True)
        if hashlib.sha256(message).hexdigest() != requests[-1]:
            raise ValueError("provider payload differs from authorized bytes")
        domain, raw = message.split(b"\n", 1)
        if domain != b"provability-fabric/egress/v2/Ed25519":
            raise ValueError("wrong certificate domain")
        payloads.append(json.loads(raw)["permission_evidence"]["action_type"])
        signer = wrong_key if len(payloads) == 2 else provider
        return {"key_id": "test-key", "signature": b64(signer.sign(message))}

    actions = work / "actions.jsonl"
    records = [
        {"action": "first"},
        {"action": "second"},
        {"action": "missing-budget", "privacy_epsilon": 0.1, "privacy_delta": 0.001},
        {"action": "partial", "privacy_epsilon": 0.1},
    ]
    actions.write_text("".join(json.dumps(row) + "\n" for row in records), encoding="utf-8")
    binaries = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "debug"
    with serve(issue) as issuer_url, serve(sign, tls) as gateway:
        settings = {
            "PATH": os.environ["PATH"], "HOME": str(work), "SSL_CERT_FILE": str(cert),
            "KMS_ISSUER_PUBLIC_KEY_HEX": issuer.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex(),
            "KMS_POD_IDENTITY": "fixture-pod", "KMS_KEY_ID": "test-key",
            "KMS_POLICY_HASH": "policy", "KMS_ENDPOINT": gateway,
            "KMS_REPLAY_DATABASE_URL": database,
        }
        subprocess.run([binaries / "kms-proxy", "--init-replay-db"], env=settings,
                       timeout=10, check=True)
        watcher = watcher_settings(work, actions, issuer_url, "test-key", provider.public_key())
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        check_profiles(binaries / "sidecar-watcher", watcher, opener)
        with launch(binaries / "kms-proxy", settings, 8082) as proxy, \
                launch(binaries / "sidecar-watcher", watcher, 9090) as sidecar:
            deadline = time.monotonic() + 30
            while len(payloads) < 2 and time.monotonic() < deadline:
                time.sleep(0.1)
            # Cross a second polling interval to detect redelivery.
            time.sleep(2.5)
            if proxy.poll() is not None or sidecar.poll() is not None:
                raise RuntimeError("service terminated unexpectedly")
            metrics = read_metrics(opener)
            if metrics.get("privacy_violations_total_total") != "2":
                raise RuntimeError(f"unconfigured and incomplete privacy charges must fail: {metrics}")
            if payloads != ["first", "second"] or len(set(requests)) != 2 or len(requests) != 2:
                raise RuntimeError(f"unexpected delivery counts: {payloads}, {len(requests)} grants")
            if (metrics.get("cert_issuance_total_total") != "1" or
                    metrics.get("cert_issuance_failures_total_total") != "1"):
                raise RuntimeError(f"expected one verified issuance and one rejection: {metrics}")
            print("Two distinct grants, one verified response, one rejected key, no duplicate reads")
        # Inspect the database only after the actual proxy process has exited.
        count = subprocess.check_output(
            ["psql", "-XAt", "-v", "ON_ERROR_STOP=1", "-c",
             "SELECT COUNT(*) FROM pf_kms.reservations"],
            env={"PATH": os.environ["PATH"], "HOME": str(work), "PGDATABASE": "pf_kms_flow",
                 "PGHOST": "127.0.0.1", "PGPORT": str(endpoint.port or 5432),
                 "PGUSER": urllib.parse.unquote(endpoint.username or "postgres"),
                 "PGPASSWORD": urllib.parse.unquote(endpoint.password or "")},
            text=True, timeout=10,
        )
        if count.strip() != "2":
            raise RuntimeError("expected two durable reservations after proxy exit")
        with launch(binaries / "kms-proxy", settings, 8082):
            print("Proxy reopened the persistent grant database")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(pathlib.Path(directory))
