#!/usr/bin/env python3
"""Smoke-test actual seccomp-enabled adapter binaries on Linux x86_64."""
import hashlib
import http.server
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import unittest

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "target" / "debug"
PAYLOAD = b"adapter seccomp integration fixture"


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.send_header("Content-Type", "text/plain")
        self.send_header("Content-Length", str(len(PAYLOAD)))
        self.end_headers()
        self.wfile.write(PAYLOAD)


class AdapterSeccompCLI(unittest.TestCase):
    def test_file_read(self):
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            path = Path(directory) / "fixture.txt"
            path.write_bytes(PAYLOAD)
            result = subprocess.run(
                [str(TARGET / "fileread-adapter"), str(path)],
                env={**os.environ, "PF_FILE_READ_ROOT": directory},
                text=True, capture_output=True, timeout=30,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(PAYLOAD.decode(), result.stdout)
            self.assertEqual(path.read_bytes(), PAYLOAD)

    def test_bound_file_snapshot_and_denials(self):
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            base = Path(directory)
            root = base / "allowed"
            root.mkdir()
            path = root / "fixture.txt"
            path.write_bytes(PAYLOAD)
            outside = base / "outside.txt"
            outside.write_bytes(PAYLOAD)
            (root / "link.txt").symlink_to(outside)
            (root / "parent").symlink_to(base)
            os.link(outside, root / "hard.txt")
            digest = hashlib.sha256(PAYLOAD).hexdigest()
            env = {**os.environ, "PF_FILE_READ_ROOT": str(root)}
            binary = str(TARGET / "fileread-adapter")

            def execute(candidate, expected=digest, config=env):
                return subprocess.run([binary, "--bound-json", str(candidate), expected],
                                      env=config, text=True, capture_output=True, timeout=10)

            result = execute(path)
            self.assertEqual(result.returncode, 0, result.stderr)
            observed = json.loads(result.stdout)
            self.assertEqual(observed, {"type": "bound_file_snapshot", "sha256": digest,
                                        "size": len(PAYLOAD), "content": list(PAYLOAD)})
            without_root = {k: v for k, v in env.items() if k != "PF_FILE_READ_ROOT"}
            for candidate, expected, config in (
                (path, "0"*64, env), (path, "bad", env), (path, digest, without_root),
                (outside, digest, env), (root/"../outside.txt", digest, env),
                (root/"link.txt", digest, env), (root/"parent/outside.txt", digest, env),
                (root/"hard.txt", digest, env),
            ):
                with self.subTest(candidate=str(candidate), expected=expected):
                    denied = execute(candidate, expected, config)
                    self.assertNotEqual(denied.returncode, 0)
                    self.assertEqual(denied.stdout, "")
            path.write_bytes(b"x" * (64*1024+1))
            denied = execute(path, hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertNotEqual(denied.returncode, 0)
            self.assertEqual(denied.stdout, "")

    def test_http_get(self):
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
            worker = threading.Thread(target=server.serve_forever, daemon=True)
            worker.start()
            try:
                env = {k: v for k, v in os.environ.items()
                       if not k.lower().endswith("_proxy")}
                env["NO_PROXY"] = "127.0.0.1,localhost"
                # Exercise both direct IPv4 and hostname resolution.
                for host in ("127.0.0.1", "localhost"):
                    with self.subTest(host=host):
                        url = f"http://{host}:{server.server_port}/"
                        result = subprocess.run(
                            [str(TARGET / "httpget-adapter"), url],
                            env={**env, "PF_HTTP_GET_URL": url}, text=True, capture_output=True, timeout=40,
                        )
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertIn("Status: 200", result.stdout)
                        self.assertIn(PAYLOAD.decode(), result.stdout)
            finally:
                server.shutdown()
                worker.join(timeout=5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
