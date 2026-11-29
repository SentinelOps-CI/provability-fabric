#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Package and independently recheck a bounded disposable HTTP experiment.

The observer attests decoded HTTP observations, not server internals or
credential issuance. Trust material is selected outside the bundle.
"""
from __future__ import annotations

import argparse
import base64
import copy
import hashlib
import json
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

from retrieval_observation_contract import accepts_projection, document_mask

ROOT = Path(__file__).resolve().parents[1]
DOMAIN = b"provability-fabric/execution-attestation/v1\x00"
TRACE_MEDIA = "application/vnd.provability-fabric.evidence.execution-trace+json"
CASES = (
    ("tenant A public", "tenant-a", ["public"], 200, {"a-public", "a-public-two"}),
    ("tenant B public", "tenant-b", ["public"], 200, {"b-public"}),
    ("private denied", "tenant-a", ["private"], 403, set()),
    ("tenant A repeat", "tenant-a", ["public"], 200, {"a-public", "a-public-two"}),
)


def canonical(value: object) -> bytes:
    # Trace metadata is ASCII strings, small integers and base64. This
    # restricted domain agrees with Go's canonical JSON for this fixture.
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                      allow_nan=False).encode("ascii")


def digest(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_bytes(canonical(value) + b"\n")


def command(*args: str) -> bytes:
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True,
                          timeout=90).stdout


def run_pf(pf: Path, *args: str, reject: str | None = None) -> dict:
    proc = subprocess.run([str(pf.resolve()), *args], cwd=ROOT, capture_output=True,
                          text=True, timeout=90)
    if reject is None:
        if proc.returncode:
            raise RuntimeError(proc.stderr + proc.stdout)
    elif proc.returncode == 0 or reject not in proc.stderr + proc.stdout:
        raise RuntimeError("unexpected negative-control outcome: " + proc.stderr + proc.stdout)
    return json.loads(proc.stdout) if "--json" in args else {}


def verify_observations(observations: list[dict], public: Path) -> None:
    from test_retrieval_postgres_http import verify_receipt
    if not __debug__:
        raise RuntimeError("qualification requires Python assertions enabled")
    assert len(observations) == len(CASES)
    with tempfile.TemporaryDirectory(prefix="pf-observation-verify-") as temp:
        for index, (obs, (name, tenant, labels, status, ids)) in enumerate(
                zip(observations, CASES, strict=True)):
            mask, receipt_verified = 0, False
            assert set(obs) == {"case", "request", "credential_digest", "status", "response"}
            assert obs["case"] == name and obs["status"] == status
            assert obs["request"] == {"query": "integration-query", "tenant": tenant,
                                      "subject_id": "user_ci", "labels_filter": labels, "limit": 10}
            assert len(bytes.fromhex(obs["credential_digest"])) == 32
            response = obs["response"]
            if status == 200:
                assert isinstance(response, dict)
                assert set(response) == {"results", "receipt", "total_count", "query_time_ms"}
                results = response["results"]
                assert len(results) == len(ids) and {r["document_id"] for r in results} == ids
                assert all(r["labels"] == labels for r in results)
                verify_receipt(response, obs["request"], public, Path(temp))
                mask = document_mask([r["document_id"] for r in results])
                receipt_verified = True
            else:
                # Axum's status-only denial yields an empty decoded body.
                assert response == {}, "unexpected forbidden response body"
            assert accepts_projection(index, obs["status"], mask, receipt_verified)
        assert observations[0]["credential_digest"] == observations[3]["credential_digest"]
        assert (observations[0]["response"]["receipt"]["result_hash"]
                == observations[3]["response"]["receipt"]["result_hash"])


def verify(root: Path, pf: Path, trust_dir: Path) -> None:
    if not __debug__:
        raise RuntimeError("qualification requires Python assertions enabled")
    bundle = root / "bundle" / "bundle.json"
    trust = trust_dir / "trust.json"
    trace_path = root / "bundle" / "trace.json"
    report = run_pf(pf, "evidence", "validate", str(bundle), "--strict",
                    "--execution-attestation-trust", str(trust), "--json")
    assert report["status"] == "pass"
    replay = run_pf(pf, "evidence", "replay", "--bundle", str(bundle),
                    "--execution-attestation-trust", str(trust), "--json")
    assert replay["status"] == "pass" and replay["trace_found"] is True
    assert replay["attestation_status"] == "pass" and replay["static_status"] == "pass"
    # Bind the semantic parser to the exact independently authenticated bytes.
    # A different unlisted file named trace.json must never substitute for
    # the manifest entry checked by the public validator.
    policy = json.loads(trust.read_bytes())
    manifest = json.loads(bundle.read_bytes())
    raw_trace = trace_path.read_bytes()
    refs = [ref for ref in manifest["artifacts"] if ref["role"] == "execution-trace"]
    assert refs == [{"role": "execution-trace", "path": "trace.json",
                     "media_type": TRACE_MEDIA, "digest": digest(raw_trace)}]
    assert refs[0]["digest"] == policy["expected_trace_digest"]
    trace = json.loads(raw_trace)
    assert trace["schema_version"] == "0.1"
    assert trace["trace_id"] == manifest["bundle_id"] == policy["expected_bundle_id"]
    assert [e["seq"] for e in trace["events"]] == list(range(len(CASES)))
    assert all(e["kind"] == "retrieval_http_observation" for e in trace["events"])
    observations = [json.loads(base64.b64decode(e["observation_base64"], validate=True))
                    for e in trace["events"]]
    verify_observations(observations, trust_dir / "receipt-public.pem")
    print("PASS independent signature, static consistency, receipt and four HTTP observation checks")


def publish(observations: list[dict], receipt_public: Path, private_dir: Path,
            root: Path, pf: Path) -> None:
    verify_observations(observations, receipt_public)
    root.mkdir(parents=True, exist_ok=False)
    bundle, verifier = root / "bundle", root / "verifier"
    bundle.mkdir()
    verifier.mkdir()
    shutil.copyfile(receipt_public, verifier / "receipt-public.pem")
    observer = private_dir / "observation-attestor.pem"
    command("openssl", "genpkey", "-algorithm", "Ed25519", "-out", str(observer))
    observer.chmod(0o600)
    der = command("openssl", "pkey", "-in", str(observer), "-pubout", "-outform", "DER")
    assert len(der) == 44 and der[:12].hex() == "302a300506032b6570032100"
    revision = command("git", "rev-parse", "HEAD").decode().strip()
    bundle_id = "retrieval-observation-" + revision
    trace = {"schema_version": "0.1", "trace_id": bundle_id,
             "events": [{"seq": i, "kind": "retrieval_http_observation",
                         "observation_base64": base64.b64encode(canonical(obs)).decode("ascii")}
                        for i, obs in enumerate(observations)]}
    trace["trace_digest"] = digest(canonical(trace))
    write_json(bundle / "trace.json", trace)
    ref = {"role": "execution-trace", "path": "trace.json", "media_type": TRACE_MEDIA,
           "digest": digest((bundle / "trace.json").read_bytes())}
    att = {"schema_version": "0.1", "attestation_id": "http-observer-1",
           "attestor": "disposable-http-observer", "signed_claim_ref": ref}
    fields = ["0.1", bundle_id, "0.1", att["attestation_id"], att["attestor"],
              ref["role"], ref["path"], ref["media_type"], ref["digest"], ""]
    message = private_dir / "observation-signing-input"
    message.write_bytes(DOMAIN + b"".join(struct.pack(">Q", len(f.encode("utf-8")))
                                         + f.encode("utf-8") for f in fields))
    sig = command("openssl", "pkeyutl", "-sign", "-inkey", str(observer), "-rawin", "-in", str(message))
    assert len(sig) == 64
    att["signature"] = "ed25519-execution-v1:" + base64.b64encode(sig).decode("ascii")
    write_json(bundle / "attestation.json", att)
    write_json(bundle / "manifest.json", {"schema_version": "0.1", "bundle_id": bundle_id,
               "producer": "disposable-http-observer", "artifacts": [
                   {"role": "execution-trace", "path": "trace.json"},
                   {"role": "attestation", "path": "attestation.json"}]})
    write_json(verifier / "trust.json", {"profile": "ed25519-execution-v1",
               "expected_bundle_id": bundle_id, "expected_trace_digest": ref["digest"],
               "attestor": att["attestor"], "public_key_base64": base64.b64encode(der[12:]).decode("ascii")})
    def pack(directory: Path) -> None:
        run_pf(pf, "evidence", "bundle", "pack", "--manifest", str(directory / "manifest.json"),
               "--out", str(directory / "bundle.json"))
    pack(bundle)
    verify(root, pf, verifier)
    # Mutations are isolated from the retained positive bundle.
    with tempfile.TemporaryDirectory(prefix="pf-observation-mutation-") as tmp:
        corrupt = Path(tmp) / "bundle"
        shutil.copytree(bundle, corrupt)
        trace_file = corrupt / "trace.json"
        trace_file.write_bytes(trace_file.read_bytes() + b" ")
        args = ("evidence", "validate", str(corrupt / "bundle.json"), "--strict",
                "--execution-attestation-trust", str(verifier / "trust.json"), "--json")
        run_pf(pf, *args, reject="digest mismatch")
        pack(corrupt)
        run_pf(pf, *args, reject="signed_claim_ref")
    altered = copy.deepcopy(observations)
    altered[0]["response"]["results"][0]["content"] += " altered"
    try:
        verify_observations(altered, receipt_public)
    except (AssertionError, subprocess.CalledProcessError):
        pass
    else:
        raise RuntimeError("altered result unexpectedly verified")
    write_json(root / "qualification.json", {"revision": revision, "scope": "disposable-http-observations",
               "observations": len(CASES), "raw_digest_mutation": "rejected",
               "repacked_mutation": "rejected", "result_mutation": "rejected",
               "repeat": "equal signed result commitment"})
    print("PASS corrupted bytes, repacked bytes and altered receipt-bound result rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("pf", type=Path)
    parser.add_argument("--trust-dir", type=Path, required=True,
                        help="Independently selected directory containing trust.json and receipt-public.pem")
    args = parser.parse_args()
    verify(args.archive.resolve(), args.pf.resolve(), args.trust_dir.resolve())
