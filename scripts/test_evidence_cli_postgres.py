#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise the actual CLI and evidence binary against disposable PostgreSQL.

The CI administrator provisions the schema and restricted runtime role.
Credentials exist only in an isolated temporary directory. HTTP is an
explicit loopback-only client exception, not production transport.
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import socket
import ssl
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from threading import Lock, Thread
import subprocess
import sys
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, build_opener, ProxyHandler

HTTP = build_opener(ProxyHandler({}))

def qualify_tls(cli, origin, root, paths, tokens):
    """Real Go TLS verification against a local CA and fixed test proxy."""
    tls = root / "tls"
    tls.mkdir(mode=0o700)
    def openssl(*args):
        subprocess.run(["openssl", *args], cwd=tls, check=True, capture_output=True)
    for name in ("trusted", "untrusted"):
        openssl("req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "2",
                "-subj", "/CN=PF disposable " + name + " CA",
                "-addext", "basicConstraints=critical,CA:TRUE",
                "-addext", "keyUsage=critical,keyCertSign,cRLSign",
                "-keyout", name + ".key", "-out", name + ".pem")
    openssl("req", "-new", "-newkey", "rsa:2048", "-nodes",
            "-subj", "/CN=PF evidence fixture",
            "-keyout", "server.key", "-out", "server.csr")
    (tls / "server.ext").write_text(
        "basicConstraints=critical,CA:FALSE\n"
        "keyUsage=critical,digitalSignature,keyEncipherment\n"
        "extendedKeyUsage=serverAuth\nsubjectAltName=IP:127.0.0.1\n")
    openssl("x509", "-req", "-in", "server.csr", "-CA", "trusted.pem",
            "-CAkey", "trusted.key", "-CAcreateserial", "-days", "2",
            "-extfile", "server.ext", "-out", "server.pem")
    openssl("verify", "-CAfile", "trusted.pem", "-verify_ip", "127.0.0.1", "server.pem")
    (tls / "empty-roots").mkdir()
    forwarded = []
    lock = Lock()

    class Proxy(BaseHTTPRequestHandler):
        def log_message(self, *_args):
            pass

        def do_POST(self):
            if self.path != "/api/v1/evidence/search":
                self.send_error(404)
                return
            length = int(self.headers.get("Content-Length", "-1"))
            auth = self.headers.get_all("Authorization", [])
            if not 0 <= length <= 65536 or len(auth) != 1:
                self.send_error(400)
                return
            body = self.rfile.read(length)
            with lock:
                forwarded.append(1)
            request = Request(origin + self.path, data=body, method="POST",
                              headers={"Content-Type": "application/json",
                                       "Authorization": auth[0]})
            try:
                with HTTP.open(request, timeout=5) as response:
                    code, data = response.status, response.read(4 * 1024 * 1024 + 1)
            except HTTPError as error:
                with error:
                    code, data = error.code, error.read(4 * 1024 * 1024 + 1)
            except (URLError, TimeoutError):
                self.send_error(502)
                return
            if len(data) > 4 * 1024 * 1024:
                self.send_error(502)
                return
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

    with ThreadingHTTPServer(("127.0.0.1", 0), Proxy) as server:
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.minimum_version = ssl.TLSVersion.TLSv1_2
        context.load_cert_chain(tls / "server.pem", tls / "server.key")
        server.socket = context.wrap_socket(server.socket, server_side=True)
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        port = server.server_address[1]
        try:
            def search(name, host="127.0.0.1", ca="trusted", tenant=None, expected=None):
                env = dict(os.environ, SSL_CERT_FILE=str(tls / (ca + ".pem")),
                           SSL_CERT_DIR=str(tls / "empty-roots"))
                args = [str(cli.resolve()), "cert", "search", "--evidence-url",
                        f"https://{host}:{port}", "--credential-file", str(paths[name]), "--json"]
                if tenant:
                    args.extend(["--tenant", tenant])
                result = subprocess.run(args, env=env, capture_output=True, text=True, timeout=20)
                assert all(token not in result.stdout + result.stderr for token in tokens.values())
                if expected:
                    assert result.returncode != 0 and expected in result.stderr, result.stderr
                    assert not result.stdout.strip()
                    return None
                assert result.returncode == 0, result.stderr
                return json.loads(result.stdout)

            for name, tenant in (("a", "tenant-a"), ("b", "tenant-b")):
                result = search(name)
                assert result["total"] == 1 and len(result["certificates"]) == 1
                assert result["certificates"][0]["tenant_id"] == tenant
            search("a", tenant="tenant-b", expected="HTTP 403")
            search("invalid", expected="HTTP 401")
            with lock:
                assert len(forwarded) == 4
            search("a", ca="untrusted", expected="transport failed")
            search("a", host="localhost", expected="transport failed")
            with lock:
                assert len(forwarded) == 4, "TLS rejection reached backend"
            print("PASS: trusted TLS tenant controls, untrusted CA and hostname rejection before forwarding")
        finally:
            server.shutdown()
            thread.join(timeout=5)
            assert not thread.is_alive()


def main(cli: Path, service: Path) -> None:
    if not __debug__ or not os.environ.get("DATABASE_URL"):
        raise RuntimeError("requires enabled assertions and disposable PostgreSQL")
    with tempfile.TemporaryDirectory(prefix="evidence-cli-") as tmp:
        root = Path(tmp)
        entries, tokens, paths = [], {}, {}
        for name, tenant, read, write in (
            ("a", "tenant-a", True, True), ("b", "tenant-b", True, True),
            ("writer", "tenant-a", False, True), ("invalid", None, False, False),
        ):
            raw = secrets.token_bytes(32)
            token = base64.urlsafe_b64encode(raw).decode().rstrip("=")
            tokens[name] = token
            paths[name] = root / (name + ".token")
            with os.fdopen(
                os.open(paths[name], os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "w"
            ) as handle:
                handle.write(token + "\n")
            if tenant:
                entries.append(dict(tenant=tenant, token_sha256=hashlib.sha256(raw).hexdigest(),
                                    read=read, write=write))
        access = root / "access.json"
        with os.fdopen(os.open(access, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "w") as handle:
            json.dump(entries, handle)
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        origin = f"http://127.0.0.1:{port}"
        env = dict(os.environ, PORT=str(port), EVIDENCE_ACCESS_FILE=str(access),
                   EVIDENCE_STORAGE_PATH="/dev/null/evidence", CERT_SIGNER_BACKEND="")
        with (root / "service.log").open("w") as log:
            process = subprocess.Popen([str(service.resolve())], env=env, stdout=log, stderr=subprocess.STDOUT)
            try:
                for _ in range(60):
                    if process.poll() is not None:
                        raise RuntimeError("service exited before readiness")
                    try:
                        with HTTP.open(origin + "/api/v1/health", timeout=2) as response:
                            health = json.load(response)
                        assert health["database"] == "connected"
                        assert health["storage_backend"] == "postgres"
                        break
                    except (URLError, TimeoutError):
                        time.sleep(0.25)
                else:
                    raise RuntimeError("service did not become ready")
                for name, tenant in (("a", "tenant-a"), ("b", "tenant-b")):
                    cert = dict(bundle_id="bundle", policy_hash="policy", proof_hash="proof",
                                automata_hash="automata", labeler_hash="labeler", ni_claim="fixture",
                                ni_monitor="inapplicable", sidecar_build="fixture", tenant_id=tenant,
                                session_id="cli-shared-session", timestamp="2026-01-01T00:00:00Z")
                    req = Request(origin + "/api/v1/evidence/cert", data=json.dumps(cert).encode(),
                                  headers={"Content-Type": "application/json",
                                           "Authorization": "Bearer " + tokens[name]}, method="POST")
                    with HTTP.open(req, timeout=5) as response:
                        assert response.status == 201

                def search(name, *flags, expected=None, transport=True):
                    args = [str(cli.resolve()), "cert", "search", "--evidence-url", origin,
                            "--credential-file", str(paths[name]), "--json", *flags]
                    if transport:
                        args.append("--allow-loopback-http")
                    result = subprocess.run(args, capture_output=True, text=True, timeout=15)
                    assert all(token not in result.stdout + result.stderr for token in tokens.values())
                    if expected is not None:
                        assert result.returncode != 0 and expected in result.stderr, result.stderr
                        assert not result.stdout.strip()
                        return None
                    assert result.returncode == 0, result.stderr
                    return json.loads(result.stdout)

                for name, tenant in (("a", "tenant-a"), ("b", "tenant-b")):
                    for flags in ((), ("--tenant", tenant)):
                        result = search(name, *flags)
                        assert result["total"] == 1 and len(result["certificates"]) == 1
                        assert result["certificates"][0]["tenant_id"] == tenant
                        assert result["certificates"][0]["session_id"] == "cli-shared-session"
                search("a", "--tenant", "tenant-b", expected="HTTP 403")
                search("b", "--tenant", "tenant-a", expected="HTTP 403")
                search("writer", expected="HTTP 403")
                search("invalid", expected="HTTP 401")
                search("a", expected="requires HTTPS", transport=False)
                print("PASS: 4 authorized CLI searches and 5 rejection controls against PostgreSQL service")
                qualify_tls(cli, origin, root, paths, tokens)
            finally:
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait(timeout=5)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
