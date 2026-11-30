# SPDX-License-Identifier: Apache-2.0
"""Verify GitHub artifact metadata and exact archive bytes; never approve release.

A trusted caller must supply the expected digest and identity independently of
the artifact lookup. GitHub artifact metadata does not bind a run attempt or
establish what the producer actually executed. Archive contents are not extracted.
"""
from dataclasses import dataclass
import hashlib
import hmac
from http.client import HTTPException
import json
import re
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit
from urllib.request import Request, build_opener, HTTPRedirectHandler

from tools.ci.github_run_evidence import EvidenceError, _check, _json_object

MAX_METADATA = 1024 * 1024
MAX_ARCHIVE = 64 * 1024 * 1024


@dataclass(frozen=True)
class ArtifactPolicy:
    repository: str
    repository_id: int
    run_id: int
    artifact_id: int
    name: str
    branch: str
    commit: str
    sha256: str

    def validate(self):
        _check(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", self.repository),
               "invalid repository")
        _check(all(type(n) is int and n > 0 for n in
                   (self.repository_id, self.run_id, self.artifact_id)),
               "invalid numeric identity")
        _check(isinstance(self.name, str) and bool(self.name)
               and isinstance(self.branch, str) and bool(self.branch),
               "invalid artifact or branch name")
        _check(re.fullmatch(r"[0-9a-f]{40}", self.commit), "invalid commit")
        _check(re.fullmatch(r"[0-9a-f]{64}", self.sha256), "invalid expected digest")


def verify_metadata(policy, metadata):
    """Return the exact declared archive size after verifying identity."""
    policy.validate()
    _check(type(metadata) is dict, "invalid artifact metadata")
    for key, value in {"id": policy.artifact_id, "name": policy.name,
                       "expired": False, "digest": "sha256:" + policy.sha256}.items():
        _check(type(metadata.get(key)) is type(value) and metadata[key] == value,
               "artifact mismatch: " + key)
    size = metadata.get("size_in_bytes")
    _check(type(size) is int and 0 < size <= MAX_ARCHIVE, "invalid archive size")
    run = metadata.get("workflow_run")
    _check(type(run) is dict, "missing artifact run binding")
    for key, value in {"id": policy.run_id, "repository_id": policy.repository_id,
                       "head_repository_id": policy.repository_id,
                       "head_branch": policy.branch, "head_sha": policy.commit}.items():
        _check(type(run.get(key)) is type(value) and run[key] == value,
               "artifact run mismatch: " + key)
    return size


def verify_archive(policy, size, stream):
    """Stream the ZIP bytes, enforcing exact size and independently pinned hash."""
    policy.validate()
    _check(type(size) is int and 0 < size <= MAX_ARCHIVE, "invalid archive size")
    digest = hashlib.sha256()
    count = 0
    while True:
        chunk = stream.read(min(65536, size - count + 1))
        _check(type(chunk) is bytes, "invalid archive stream")
        if not chunk:
            break
        count += len(chunk)
        _check(count <= size, "archive exceeds declared size")
        digest.update(chunk)
    _check(count == size, "truncated archive")
    _check(hmac.compare_digest(digest.hexdigest(), policy.sha256), "archive digest mismatch")
    return digest.hexdigest()


class _RejectRedirect(HTTPRedirectHandler):
    # Returning None makes urllib raise HTTPError; only the explicit ZIP
    # endpoint below is allowed to consume a single 302 response.
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _signed_url(value):
    _check(isinstance(value, str) and not any(ord(c) <= 32 or ord(c) == 127 for c in value),
           "invalid signed archive URL")
    try:
        parsed = urlsplit(value)
        host = parsed.hostname or ""
        valid = (parsed.scheme == "https" and parsed.username is None
                 and parsed.password is None and parsed.port in (None, 443)
                 and not parsed.fragment and bool(parsed.path)
                 and (host.endswith(".blob.core.windows.net")
                      or host.endswith(".actions.githubusercontent.com")))
    except ValueError:
        valid = False
    _check(valid, "unapproved signed archive origin")
    return value


def _open_metadata(opener, request, *, just_uploaded):
    """Retry only publication-lag 404s for a caller's newly uploaded artifact."""
    delays = (1, 2, 4, 8) if just_uploaded else ()
    for attempt in range(len(delays) + 1):
        try:
            return opener.open(request, timeout=20)
        except HTTPError as exc:
            status = exc.code
            exc.close()
            if status == 404 and attempt < len(delays):
                time.sleep(delays[attempt])
                continue
            # Fixed stage and numeric HTTP status only; no URL or response body.
            raise EvidenceError(f"artifact retrieval failed: metadata_transport (HTTP {status})") from None


def retrieve(policy, token, *, just_uploaded=False):
    """Read authenticated API metadata, then hash the archive via a separate
    credential-free HTTPS request. Never log signed URLs or bearer credentials.
    Set just_uploaded only for a freshly finalized upload; all identity and
    byte checks still apply, and non-404 failures are never retried.
    """
    policy.validate()
    _check(isinstance(token, str) and bool(token) and not any(c.isspace() for c in token),
           "missing or invalid API credential")
    _check(type(just_uploaded) is bool, "invalid upload retry mode")
    opener = build_opener(_RejectRedirect())
    base = (f"https://api.github.com/repos/{policy.repository}/actions/artifacts/"
            f"{policy.artifact_id}")
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "pf-artifact-verifier"}
    stage = "metadata_transport"
    try:
        with _open_metadata(opener, Request(base, headers=headers),
                            just_uploaded=just_uploaded) as response:
            _check(response.status == 200, "unexpected metadata status")
            data = response.read(MAX_METADATA + 1)
            _check(len(data) <= MAX_METADATA, "oversized metadata")
            stage = "metadata_decode"
            metadata = json.loads(data, object_pairs_hook=_json_object)
        size = verify_metadata(policy, metadata)
        stage = "redirect_transport"
        try:
            with opener.open(Request(base + "/zip", headers=headers), timeout=20):
                raise EvidenceError("expected signed archive redirect")
        except HTTPError as exc:
            try:
                _check(exc.code == 302, "unexpected archive redirect status")
                url = _signed_url(exc.headers.get("Location"))
            finally:
                exc.close()
        # New Request and opener: no API authorization header or cookie jar.
        stage = "archive_transport"
        with build_opener(_RejectRedirect()).open(
            Request(url, headers={"User-Agent": "pf-artifact-verifier",
                                  "Accept-Encoding": "identity"}), timeout=30
        ) as response:
            _check(response.status == 200, "unexpected archive status")
            stage = "archive_read"
            return verify_archive(policy, size, response)
    except (URLError, OSError, HTTPException, UnicodeError, json.JSONDecodeError):
        # Only fixed stage labels are exposed. Never interpolate the exception,
        # headers, response body, URL, or credentials into diagnostic messages.
        raise EvidenceError("artifact retrieval failed: " + stage) from None
