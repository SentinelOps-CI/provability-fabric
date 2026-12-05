# SPDX-License-Identifier: Apache-2.0
"""Verify exact pinned index and selected platform manifest bytes (no publication)."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
FROM = re.compile(r"^FROM ([^\s]+) ?(?:AS \S+)?$", re.MULTILINE)
MAX_BYTES = 16 * 1024 * 1024


def raw_manifest(reference, expected, output):
    result = subprocess.run(["docker", "buildx", "imagetools", "inspect", "--raw", reference],
                            capture_output=True, timeout=90, check=True)
    raw = result.stdout
    if len(raw) > MAX_BYTES:
        raise ValueError("registry manifest exceeds bound")
    for data in (raw, raw[:-1] if raw.endswith(b"\n") else raw):
        if "sha256:" + hashlib.sha256(data).hexdigest() == expected:
            document = json.loads(data)
            if type(document) is not dict or document.get("schemaVersion") != 2:
                raise ValueError("unsupported manifest")
            (output / (expected.replace(":", "-") + ".json")).write_bytes(data)
            return document
    raise ValueError("registry digest mismatch")


def descriptor(item):
    return (type(item) is dict and type(item.get("digest")) is str
            and DIGEST.fullmatch(item["digest"]) and type(item.get("size")) is int
            and item["size"] > 0)


def verify(dockerfile, arch, output):
    if arch not in ("amd64", "arm64"):
        raise ValueError("unsupported architecture")
    output.mkdir(parents=True, exist_ok=True)
    refs = FROM.findall(dockerfile.read_text())
    if len(refs) != 2:
        raise ValueError("expected two pinned FROM references")
    records = []
    for ref in refs:
        name, sep, pin = ref.partition("@")
        if not sep or not DIGEST.fullmatch(pin):
            raise ValueError("unpinned base")
        index = raw_manifest(ref, pin, output)
        manifests = index.get("manifests")
        if type(manifests) is not list or not manifests or not all(map(descriptor, manifests)):
            raise ValueError("invalid index descriptors")
        candidates = [m for m in manifests if isinstance(m.get("platform"), dict)
                      and m["platform"].get("os") == "linux"
                      and m["platform"].get("architecture") == arch]
        if len(candidates) != 1:
            raise ValueError("missing or ambiguous native descriptor")
        child = candidates[0]
        manifest = raw_manifest(name + "@" + child["digest"], child["digest"], output)
        if (output / (child["digest"].replace(":", "-") + ".json")).stat().st_size != child["size"]:
            raise ValueError("child manifest size mismatch")
        if not descriptor(manifest.get("config")) or type(manifest.get("layers")) is not list or not manifest["layers"] or not all(map(descriptor, manifest["layers"])):
            raise ValueError("invalid image manifest descriptors")
        records.append({"reference": ref, "platform": child["platform"],
                        "index": pin, "manifest": child["digest"],
                        "config": manifest["config"]["digest"],
                        "layers": [layer["digest"] for layer in manifest["layers"]]})
    (output / "platform-manifests.json").write_text(json.dumps(records, indent=2) + "\n")
    print("PASS: both pinned indexes and selected native manifest bytes", arch)


if __name__ == "__main__":
    try:
        verify(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
    except (ValueError, OSError, subprocess.SubprocessError, IndexError):
        raise SystemExit("pinned base platform verification failed") from None
