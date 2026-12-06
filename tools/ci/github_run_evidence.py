# SPDX-License-Identifier: Apache-2.0
"""Read-only GitHub Actions metadata verifier; never authorizes a release."""
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from http.client import HTTPException
import json
import re
from urllib.request import Request, build_opener, HTTPRedirectHandler
from urllib.error import URLError

MAX_BYTES = 4 * 1024 * 1024


class EvidenceError(ValueError):
    """Metadata is unavailable, invalid, or insufficient."""


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise EvidenceError("GitHub API redirect rejected")


def _check(condition, reason):
    if not condition:
        raise EvidenceError(reason)


def _json_object(pairs):
    obj = {}
    for key, value in pairs:
        _check(key not in obj, "duplicate JSON key")
        obj[key] = value
    return obj


def _timestamp(value):
    _check(isinstance(value, str), "invalid timestamp")
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        raise EvidenceError("invalid timestamp") from None
    _check(parsed.tzinfo is not None, "timestamp lacks offset")
    return parsed


@dataclass(frozen=True)
class Policy:
    repository: str
    repository_id: int
    workflow_id: int
    workflow_path: str
    branch: str
    commit: str
    run_id: int
    attempt: int
    required: tuple[tuple[str, tuple[str, ...]], ...]
    max_age: timedelta = timedelta(hours=24)

    def validate(self):
        _check(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", self.repository),
               "invalid repository")
        _check(all(type(n) is int and n > 0 for n in
                   (self.repository_id, self.workflow_id, self.run_id, self.attempt)),
               "invalid numeric identity")
        _check(re.fullmatch(r"[0-9a-f]{40}", self.commit), "invalid commit")
        _check(re.fullmatch(r"\.github/workflows/[A-Za-z0-9_.-]+\.ya?ml", self.workflow_path),
               "invalid workflow path")
        _check(bool(self.branch) and self.max_age > timedelta(0), "invalid policy")
        names = [name for name, _ in self.required]
        _check(bool(names) and len(names) == len(set(names)), "invalid job policy")
        _check(all(name and steps and all(steps) and len(steps) == len(set(steps))
                   for name, steps in self.required), "invalid step policy")


def verify(policy, run, jobs_response, *, now):
    """Verify exact push-run metadata against trusted policy; return no verdict
    about the executable's actual security properties or release approval.
    """
    policy.validate()
    _check(isinstance(now, datetime) and now.utcoffset() is not None, "invalid clock")
    _check(type(run) is dict and type(jobs_response) is dict, "invalid API object")
    expected = {
        "id": policy.run_id, "workflow_id": policy.workflow_id,
        "path": policy.workflow_path, "head_sha": policy.commit,
        "head_branch": policy.branch, "event": "push",
        "run_attempt": policy.attempt, "status": "completed", "conclusion": "success",
    }
    for key, value in expected.items():
        _check(type(run.get(key)) is type(value) and run[key] == value,
               "run mismatch: " + key)
    for key in ("repository", "head_repository"):
        value = run.get(key)
        _check(type(value) is dict and type(value.get("id")) is int
               and value["id"] == policy.repository_id, "repository mismatch")
    updated = _timestamp(run.get("updated_at"))
    _check(timedelta(0) <= now - updated <= policy.max_age, "run outside freshness window")
    jobs = jobs_response.get("jobs")
    total = jobs_response.get("total_count")
    _check(type(jobs) is list and type(total) is int and 0 < total <= 100
           and len(jobs) == total, "incomplete or invalid job listing")
    _check(all(type(j) is dict for j in jobs), "invalid job record")
    ids = [j.get("id") for j in jobs]
    _check(all(type(i) is int and i > 0 for i in ids) and len(ids) == len(set(ids)),
           "invalid or duplicate job identity")
    verified = []
    for name, required_steps in policy.required:
        matched = [j for j in jobs if j.get("name") == name]
        _check(len(matched) == 1, "missing or duplicate required job: " + name)
        job = matched[0]
        for key, value in {
            "run_id": policy.run_id, "run_attempt": policy.attempt,
            "head_sha": policy.commit, "status": "completed", "conclusion": "success",
        }.items():
            _check(type(job.get(key)) is type(value) and job[key] == value,
                   "job mismatch: " + key)
        started = _timestamp(job.get("started_at"))
        completed = _timestamp(job.get("completed_at"))
        _check(started <= completed <= updated, "invalid job chronology")
        _check(timedelta(0) <= now - completed <= policy.max_age,
               "job outside freshness window")
        steps = job.get("steps")
        _check(type(steps) is list and all(type(s) is dict for s in steps),
               "invalid job steps")
        for step in required_steps:
            selected = [s for s in steps if s.get("name") == step]
            _check(len(selected) == 1 and selected[0].get("status") == "completed"
                   and selected[0].get("conclusion") == "success",
                   "required step absent, ambiguous or unsuccessful: " + step)
        verified.append(job["id"])
    return tuple(verified)


def retrieve(policy, token, *, now=None):
    """Fetch only fixed GitHub API paths. The token is never logged."""
    policy.validate()
    _check(isinstance(token, str) and bool(token) and not any(c.isspace() for c in token),
           "missing or invalid API credential")
    opener = build_opener(NoRedirect())
    root = "https://api.github.com/repos/" + policy.repository + "/actions/runs/"
    def read(suffix, stage):
        req = Request(root + suffix, headers={
            "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "pf-release-metadata-verifier",
        })
        try:
            with opener.open(req, timeout=20) as response:
                _check(response.status == 200, "unexpected HTTP status")
                data = response.read(MAX_BYTES + 1)
                _check(len(data) <= MAX_BYTES, "API response exceeds limit")
                stage += "_decode"
                obj = json.loads(data, object_pairs_hook=_json_object)
                _check(type(obj) is dict, "invalid API object")
                # Bound structural depth independently of the Python decoder.
                stack = [(obj, 1)]
                while stack:
                    value, depth = stack.pop()
                    if type(value) in (dict, list):
                        _check(depth <= 32, "API response exceeds nesting limit")
                        children = value.values() if type(value) is dict else value
                        stack.extend((child, depth + 1) for child in children
                                     if type(child) in (dict, list))
                return obj
        except EvidenceError:
            raise
        except (URLError, OSError, HTTPException, ValueError, RecursionError):
            # Never chain transport or parser exceptions containing response data.
            raise EvidenceError("GitHub API retrieval failed: " + stage) from None
    run = read(str(policy.run_id), "run")
    jobs = read(f"{policy.run_id}/attempts/{policy.attempt}/jobs?per_page=100", "jobs")
    return verify(policy, run, jobs, now=now or datetime.now(timezone.utc))
