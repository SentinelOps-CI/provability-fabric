# SPDX-License-Identifier: Apache-2.0
"""Prepare an isolated, native Cargo resolution experiment; never import a lock."""
import pathlib
import re
import subprocess
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[1]
EXPECTED = {
    "bench/Cargo.toml", "core/crypto/dsse-rs/Cargo.toml",
    "runtime/kms-proxy/Cargo.toml", "runtime/retrieval-gateway/Cargo.toml",
    "runtime/sidecar-watcher/Cargo.toml",
}

def main():
    import os
    os.chdir(ROOT)
    manifest_paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "Cargo.toml", "*/Cargo.toml"]
    ).decode().split("\0")
    found = set()
    for name in filter(None, manifest_paths):
        path = pathlib.Path(name)
        original = path.read_text()
        updated, count = re.subn(
            r'(?m)^(ed25519-dalek\s*=\s*(?:\{\s*version\s*=\s*)?)"[^"]+"',
            r'\g<1>"=3.0.0"', original,
        )
        if count:
            if count != 1:
                raise SystemExit(f"ambiguous declaration: {name}")
            found.add(name)
            path.write_text(updated)
    if found != EXPECTED:
        raise SystemExit(f"unexpected direct dependency inventory: {sorted(found)}")
    subprocess.run(["cargo", "update", "-p", "ed25519-dalek", "--precise", "3.0.0"], check=True)
    subprocess.run(["cargo", "update", "-p", "curve25519-dalek", "--precise", "5.1.0"], check=True)
    packages = tomllib.loads(pathlib.Path("Cargo.lock").read_text())["package"]
    for name, version in (("ed25519-dalek", "3.0.0"), ("curve25519-dalek", "5.1.0")):
        matches = [p for p in packages if p["name"] == name]
        if (len(matches) != 1 or matches[0]["version"] != version
                or not matches[0].get("source", "").startswith("registry+")
                or not re.fullmatch(r"[0-9a-f]{64}", matches[0].get("checksum", ""))):
            raise SystemExit(f"unqualified resolution: {name}")
    subprocess.run(["cargo", "metadata", "--locked", "--all-features", "--format-version", "1"], check=True)

if __name__ == "__main__":
    main()
