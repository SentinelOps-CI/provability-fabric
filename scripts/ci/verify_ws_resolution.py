# SPDX-License-Identifier: Apache-2.0
"""Check the recovered native ws-only update against its immutable baseline."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

VERSION = "8.23.0"
BASELINE = "a02b9689dbfc0cc2f659e6828753d3300ed165b8"
ARCHIVE = "20f87ef7ba9c535b10754295e5da1f41e5b60a3b251dff3f366e336995e6b759"
INTEGRITY = "sha512-wCkmX8QMOrKjgO8HW2WyDbTSGeqkocxgDzS9iR79rEAexty6/2qzilx3Ag8Tqf9ykop3irLKle0MtVn5qjVnoQ=="
FILES = {
    "package-lock.json": ("runtime/ledger", "runtime/ledger/node_modules/ws"),
    "runtime/ledger/package-lock.json": ("", "node_modules/ws"),
    "demos/verifiable-mcp-fraud/package-lock.json": ("", "node_modules/ws"),
}
MANIFESTS = ("runtime/ledger/package.json", "demos/verifiable-mcp-fraud/package.json")
HASHES = {
    "package-lock.json": "a17d2adf731574119aa3123f135db432a1cfeee967345be02b2409291a7df3bb",
    "runtime/ledger/package-lock.json": "9040180ded70eca1c0d1985e525e390c518cdcdb5c3f31e160e93d561dd5785c",
    "demos/verifiable-mcp-fraud/package-lock.json": "0e46b0341146ac013d576c03265bc16aed48b3ee1aa55ed65060f77725abaa3a",
    "runtime/ledger/package.json": "f67d6daba5d892be1261d6120a45e148b87da12edb8569974f99509cb18a882e",
    "demos/verifiable-mcp-fraud/package.json": "1e95819c2c61c78230f80e0f872d4107af6538509af5ab09d4d3581686dc69ad",
}


def read(path):
    return json.loads(Path(path).read_bytes())


def original(path):
    return json.loads(subprocess.check_output(["git", "show", BASELINE + ":" + path]))


def check(registry):
    expected = read(registry)
    tarball = f"https://registry.npmjs.org/ws/-/ws-{VERSION}.tgz"
    assert expected["tarball"] == tarball and expected["integrity"] == INTEGRITY
    for path, digest in HASHES.items():
        assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == digest, path
    for path in MANIFESTS:
        before, after = original(path), read(path)
        assert before["dependencies"]["ws"] in ("8.21.0", "^8.22.0"), path
        before["dependencies"]["ws"] = VERSION
        assert before == after, f"unexpected manifest change: {path}"
    for path, (owner, target) in FILES.items():
        old, new = original(path), read(path)
        op = old["packages"]
        # Exact consumer inventory; relocation is allowed only to this workspace
        # and only because no other package declares a ws runtime/peer edge.
        for graph, expected_node in ((op, "node_modules/ws"), (new["packages"], target)):
            nodes = [key for key in graph if key.split("/")[-2:] == ["node_modules", "ws"]]
            assert nodes == [expected_node], (path, nodes)
            edges = [(key, field) for key, package in graph.items()
                     for field in ("dependencies", "devDependencies", "optionalDependencies", "peerDependencies")
                     if "ws" in package.get(field, {})]
            assert edges == [(owner, "dependencies")], (path, edges)
        entry = op.pop("node_modules/ws")
        assert entry["version"] in ("8.21.0", "8.22.0")
        assert target not in op
        entry.update(version=VERSION, resolved=tarball, integrity=INTEGRITY, license="MIT")
        op[target] = entry
        op[owner]["dependencies"]["ws"] = VERSION
        assert old == new, f"unrelated package entry changed: {path}"
        print("PASS exact recovered ws-only graph", path, target, flush=True)
    for path, digest in HASHES.items():
        print(digest + "  " + path)


if __name__ == "__main__":
    check(sys.argv[1])
