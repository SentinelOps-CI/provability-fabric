# SPDX-License-Identifier: Apache-2.0
"""Adjudicate native ws-only resolver changes across all three installation paths."""
import json
from pathlib import Path
import subprocess
import sys

VERSION = "8.23.0"
FILES = {
    "package-lock.json": "runtime/ledger",
    "runtime/ledger/package-lock.json": "",
    "demos/verifiable-mcp-fraud/package-lock.json": "",
}
MANIFESTS = ("runtime/ledger/package.json", "demos/verifiable-mcp-fraud/package.json")


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def original(path):
    return json.loads(subprocess.check_output(["git", "show", "HEAD:" + path]))


def check(registry):
    expected = read(registry)
    assert expected["tarball"] == f"https://registry.npmjs.org/ws/-/ws-{VERSION}.tgz"
    assert expected["integrity"].startswith("sha512-")
    for path in MANIFESTS:
        before, after = original(path), read(path)
        assert before["dependencies"]["ws"] in ("8.21.0", "^8.22.0"), path
        before["dependencies"]["ws"] = VERSION
        assert before == after, f"unexpected manifest change: {path}"
    for path, owner in FILES.items():
        old, new = original(path), read(path)
        op, np = old.pop("packages"), new.pop("packages")
        assert old == new and set(op) == set(np), f"unrelated graph changes: {path}"
        ws = [p for p in np if p.endswith("/ws") and "/node_modules/" in "/" + p]
        assert ws == ["node_modules/ws"], (path, ws)
        assert np[owner]["dependencies"]["ws"] == VERSION
        op[owner]["dependencies"]["ws"] = VERSION
        target = np["node_modules/ws"]
        assert (target["version"], target["resolved"], target["integrity"]) == (
            VERSION, expected["tarball"], expected["integrity"]), path
        op["node_modules/ws"] = target
        assert op == np, f"unrelated package entry changed: {path}"
        print("PASS exact native ws-only graph", path, flush=True)
    changed = set(subprocess.check_output(["git", "diff", "--name-only"]).decode().splitlines())
    assert changed == set(FILES) | set(MANIFESTS), changed


if __name__ == "__main__":
    check(sys.argv[1])
