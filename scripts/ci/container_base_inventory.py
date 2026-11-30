#!/usr/bin/env python3
"""Capture and verify registry manifest identities for tracked Dockerfile bases.

This is an inventory and identity check, not a vulnerability or publisher
attestation. No mutable reference is rewritten by this program.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
FROM = re.compile(r"^\s*FROM\s+(?:--platform=\S+\s+)?(\S+)(?:\s+AS\s+(\S+))?\s*$", re.I)
MAX_MANIFEST_BYTES = 16 << 20


def command(args: list[str], root: Path) -> bytes:
    result = subprocess.run(args, cwd=root, capture_output=True, timeout=90, check=True)
    if len(result.stdout) > MAX_MANIFEST_BYTES:
        raise ValueError("registry or inventory response exceeds supported size")
    return result.stdout


def parse_dockerfile(path: str, content: str) -> list[dict]:
    stages = set()
    rows = []
    for line_no, line in enumerate(content.splitlines(), 1):
        if not re.match(r"^\s*FROM(?:\s|$)", line, re.I):
            continue
        match = FROM.fullmatch(line)
        if match is None:
            raise ValueError(f"{path}:{line_no}: unsupported FROM syntax")
        reference, stage = match.groups()
        if "$" in reference or "\\" in reference:
            raise ValueError(f"{path}:{line_no}: dynamic base requires explicit resolution")
        if reference.lower() not in stages and reference != "scratch":
            if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9./_:@-]*", reference):
                raise ValueError(f"{path}:{line_no}: unsupported base reference")
            if "@" in reference and not DIGEST.fullmatch(reference.rsplit("@", 1)[1]):
                raise ValueError(f"{path}:{line_no}: unsupported digest")
            rows.append({"path": path, "line": line_no, "reference": reference})
        if stage:
            stages.add(stage.lower())
    return rows


def manifest_bytes(raw: bytes, digest: str) -> bytes:
    # Some command versions append one display newline. Accept only the
    # exact byte sequence matching the authoritative advertised digest.
    for candidate in (raw, raw[:-1] if raw.endswith(b"\n") else raw):
        if "sha256:" + hashlib.sha256(candidate).hexdigest() == digest:
            return candidate
    raise ValueError("registry manifest bytes do not match advertised digest")


def classify_failure(exc: Exception) -> str:
    # Do not reproduce arbitrary registry output, signed URLs or credentials.
    if isinstance(exc, subprocess.TimeoutExpired):
        return "command_timeout"
    if isinstance(exc, subprocess.CalledProcessError):
        stderr = (exc.stderr or b"").decode("utf-8", errors="replace").lower()
        for category, markers in (
            ("manifest_missing", ("manifest unknown", "manifest_unknown", "not found", "404")),
            ("registry_authentication", ("unauthorized", "authentication required", "401", "403")),
            ("registry_rate_limit", ("toomanyrequests", "too many requests", "429")),
            ("registry_network", ("i/o timeout", "no such host", "connection refused", "temporary failure in name resolution")),
        ):
            if any(marker in stderr for marker in markers):
                return category
        return "registry_command_failed"
    if isinstance(exc, ValueError):
        return "invalid_identity_or_manifest"
    return "local_io_failed"


def inspect_reference(root: Path, reference: str, output: Path) -> dict:
    summary = command(["docker", "buildx", "imagetools", "inspect", reference], root).decode("utf-8")
    matches = re.findall(r"^Digest:\s+(sha256:[0-9a-f]{64})\s*$", summary, re.M)
    if len(matches) != 1:
        raise ValueError("expected exactly one top-level registry digest")
    digest = matches[0]
    if "@" in reference and reference.rsplit("@", 1)[1] != digest:
        raise ValueError("pinned reference resolved to a different digest")
    pinned = reference.split("@", 1)[0] + "@" + digest
    raw = command(["docker", "buildx", "imagetools", "inspect", "--raw", pinned], root)
    verified = manifest_bytes(raw, digest)
    data = json.loads(verified)
    if not isinstance(data, dict) or data.get("schemaVersion") != 2:
        raise ValueError("unsupported registry manifest schema")
    platforms = []
    if "manifests" in data:
        if not isinstance(data["manifests"], list) or not data["manifests"]:
            raise ValueError("empty or malformed manifest index")
        for item in data["manifests"]:
            if not isinstance(item, dict) or not DIGEST.fullmatch(str(item.get("digest", ""))):
                raise ValueError("invalid manifest descriptor")
            platform = item.get("platform")
            if isinstance(platform, dict):
                platforms.append({"digest": item["digest"], "platform": platform})
    elif not isinstance(data.get("config"), dict) or not DIGEST.fullmatch(str(data["config"].get("digest", ""))):
        raise ValueError("unsupported image manifest")
    file = output / (digest.replace(":", "-") + ".json")
    file.write_bytes(verified)
    return {"reference": reference, "resolved": pinned, "digest": digest,
            "media_type": data.get("mediaType"), "platform_descriptors": platforms,
            "manifest_file": file.name}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--candidate", action="append", default=[],
                        help="Separate exploratory registry reference; never replaces tracked bases")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    tracked = command(["git", "ls-files", "-z"], root).decode("utf-8").split("\0")
    dockerfiles = sorted(p for p in tracked if Path(p).name == "Dockerfile")
    if not dockerfiles:
        raise ValueError("no tracked Dockerfiles found")
    rows = [row for path in dockerfiles for row in
            parse_dockerfile(path, (root / path).read_text(encoding="utf-8"))]
    if not rows:
        raise ValueError("no external base references found")
    resolved, failures = {}, []
    for reference in sorted({row["reference"] for row in rows}):
        try:
            resolved[reference] = inspect_reference(root, reference, output)
            print("VERIFIED_REGISTRY_MANIFEST", reference, resolved[reference]["digest"], flush=True)
            platforms = resolved[reference]["platform_descriptors"]
            print("REGISTRY_PLATFORM_DESCRIPTORS", reference, json.dumps(platforms, sort_keys=True), flush=True)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            category = classify_failure(exc)
            failures.append({"reference": reference, "error_type": type(exc).__name__, "category": category})
            print("UNRESOLVED_REGISTRY_MANIFEST", reference, category, flush=True)
    candidates = {}
    for reference in sorted(set(args.candidate)):
        if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9./_:@-]*", reference):
            raise ValueError("invalid candidate reference")
        try:
            candidate = inspect_reference(root, reference, output)
            candidates[reference] = {"status": "verified_identity", **candidate}
            print("CANDIDATE_REGISTRY_MANIFEST", reference, candidate["digest"], flush=True)
            print("CANDIDATE_PLATFORM_DESCRIPTORS", reference,
                  json.dumps(candidate["platform_descriptors"], sort_keys=True), flush=True)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            category = classify_failure(exc)
            candidates[reference] = {"status": "unresolved", "category": category}
            print("CANDIDATE_UNRESOLVED", reference, category, flush=True)
    report = {"candidate_probes": candidates, "source_sha": command(["git", "rev-parse", "HEAD"], root).decode().strip(),
              "dockerfile_count": len(dockerfiles), "base_count": len(rows),
              "pinned_count": sum("@" in row["reference"] for row in rows),
              "bases": rows, "resolved": resolved, "failures": failures,
              "scope": "registry manifest identity only; no security or build approval"}
    (output / "inventory.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Inventory: {len(rows)} base uses, {len(resolved)} distinct references verified, {len(failures)} failed")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
