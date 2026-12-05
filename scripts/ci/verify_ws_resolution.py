# SPDX-License-Identifier: Apache-2.0
"""Verify historical native ws import and exact subsequent standalone correction."""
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


HISTORICAL = "82ab53340620d3263ec1ee08743eb276b4349049"


def historical_bytes(path):
    return subprocess.check_output(["git", "show", HISTORICAL + ":" + path])


def historical(path):
    return json.loads(historical_bytes(path))


def check(registry):
    expected = read(registry)
    tarball = f"https://registry.npmjs.org/ws/-/ws-{VERSION}.tgz"
    assert expected["tarball"] == tarball and expected["integrity"] == INTEGRITY
    for path, digest in HASHES.items():
        assert hashlib.sha256(historical_bytes(path)).hexdigest() == digest, path
    for path in MANIFESTS:
        before, after = original(path), historical(path)
        assert before["dependencies"]["ws"] in ("8.21.0", "^8.22.0"), path
        before["dependencies"]["ws"] = VERSION
        assert before == after, f"unexpected manifest change: {path}"
    for path, (owner, target) in FILES.items():
        old, new = original(path), historical(path)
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


def check_cross_spawn(registry):
    """Verify only the three standalone cross-spawn corrections after ws import."""
    expected = read(registry)
    workspace = historical("package-lock.json")
    assert read("package-lock.json") == workspace
    assert Path("package-lock.json").read_bytes() == historical_bytes("package-lock.json")
    source = workspace["packages"]["node_modules/cross-spawn"]
    assert source["version"] == "7.1.2"
    assert source["resolved"] == expected["tarball"]
    assert source["integrity"] == expected["integrity"]
    assert source["resolved"] == "https://registry.npmjs.org/cross-spawn/-/cross-spawn-7.1.2.tgz"
    for directory in ("runtime/ledger", "core/sdk/typescript", "demos/verifiable-mcp-fraud"):
        manifest = directory + "/package.json"
        lock = directory + "/package-lock.json"
        before = historical(manifest)
        assert before["overrides"]["cross-spawn@^7.0.0"] == "7.1.0"
        before["overrides"]["cross-spawn@^7.0.0"] = "7.1.2"
        assert before == read(manifest), manifest
        graph = historical(lock)
        packages = graph["packages"]
        nodes = [key for key in packages if key.endswith("/cross-spawn")]
        assert nodes == ["node_modules/cross-spawn"], (lock, nodes)
        entry = packages[nodes[0]]
        assert entry["version"] == "7.1.0"
        for field in ("dependencies", "engines", "license"):
            assert entry[field] == source[field], (lock, field)
        for field in ("version", "resolved", "integrity"):
            entry[field] = source[field]
        assert graph == read(lock), lock
        print("PASS exact standalone cross-spawn delta", lock, flush=True)
    assert hashlib.sha256(Path("demos/verifiable-mcp-fraud/package-lock.json").read_bytes()).hexdigest() == "1114d1be256e026c86e91aa43941de1dffe3be817c2529e39eb764d543c93aaa"
    assert hashlib.sha256(Path("runtime/ledger/package-lock.json").read_bytes()).hexdigest() == "a759556e4615550af5cc3a3efcf6e5dc977346a421a237821eb64c95f6988c2e"


if __name__ == "__main__":
    check(sys.argv[1])
    check_cross_spawn(sys.argv[2])
