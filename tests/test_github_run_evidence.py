# SPDX-License-Identifier: Apache-2.0
import copy
import io
import json
import traceback
from http.client import IncompleteRead
from urllib.error import URLError
from unittest.mock import Mock, patch
from datetime import datetime, timedelta, timezone
import unittest
from tools.ci.github_run_evidence import EvidenceError, Policy, retrieve, verify

NOW = datetime(2026, 11, 29, 12, tzinfo=timezone.utc)
POLICY = Policy("owner/repo", 1, 2, ".github/workflows/ci.yml", "main",
                "a" * 40, 3, 1, (("gate", ("test",)),))


def fixture():
    run = dict(id=3, workflow_id=2, path=POLICY.workflow_path, head_sha=POLICY.commit,
               head_branch="main", event="push", run_attempt=1, status="completed",
               conclusion="success", repository={"id": 1}, head_repository={"id": 1},
               updated_at=NOW.isoformat())
    job = dict(id=4, name="gate", run_id=3, run_attempt=1, head_sha=POLICY.commit,
               status="completed", conclusion="success",
               started_at=(NOW - timedelta(minutes=5)).isoformat(),
               completed_at=NOW.isoformat(),
               steps=[dict(name="test", status="completed", conclusion="success")])
    return run, {"total_count": 1, "jobs": [job]}


class GitHubEvidenceTests(unittest.TestCase):
    def reject(self, run, jobs):
        with self.assertRaises(EvidenceError):
            verify(POLICY, run, jobs, now=NOW)

    def test_valid_metadata(self):
        self.assertEqual(verify(POLICY, *fixture(), now=NOW), (4,))

    def test_run_binding(self):
        for key, value in (
            ("id", True), ("workflow_id", 9), ("path", "other"),
            ("head_sha", "b" * 40), ("head_branch", "other"), ("event", "pull_request"),
            ("run_attempt", 2), ("status", "in_progress"), ("conclusion", "failure"),
            ("repository", {"id": 9}), ("head_repository", {"id": 9}),
        ):
            run, jobs = fixture()
            run[key] = value
            with self.subTest(key=key):
                self.reject(run, jobs)

    def test_freshness(self):
        for value in (NOW - timedelta(hours=25), NOW + timedelta(seconds=1)):
            run, jobs = fixture()
            run["updated_at"] = value.isoformat()
            self.reject(run, jobs)
        run, jobs = fixture()
        run["updated_at"] = "invalid"
        self.reject(run, jobs)

    def test_job_freshness_is_not_refreshed_by_run_metadata(self):
        for started, completed in (
            (NOW - timedelta(hours=26), NOW - timedelta(hours=25)),
            (NOW - timedelta(minutes=1), NOW + timedelta(seconds=1)),
            (NOW, NOW - timedelta(seconds=1)),
            (None, NOW),
            (NOW, None),
        ):
            with self.subTest(started=started, completed=completed):
                run, jobs = fixture()
                jobs["jobs"][0].update(
                    started_at=started.isoformat() if started else None,
                    completed_at=completed.isoformat() if completed else None,
                )
                self.reject(run, jobs)

    def test_transport_and_parser_failures_are_redacted(self):
        class Response(io.BytesIO):
            status = 200

        class Broken(Response):
            def read(self, *args):
                raise IncompleteRead(b"secret-response-body", 10)

        secret = "secret-transport-url"
        token = "secret-bearer-token"
        run, jobs = fixture()
        for stage, results in (
            ("run", [URLError(secret)]),
            ("run", [Broken()]),
            ("run_decode", [Response(b'{"secret-response-body":')]),
            ("jobs", [Response(json.dumps(run).encode()), Broken()]),
            ("jobs_decode", [Response(json.dumps(run).encode()), Response(b"{")]),
        ):
            with self.subTest(stage=stage):
                opener = Mock()
                opener.open.side_effect = results
                with patch("tools.ci.github_run_evidence.build_opener", return_value=opener):
                    try:
                        retrieve(POLICY, token, now=NOW)
                    except EvidenceError as error:
                        self.assertEqual(str(error), "GitHub API retrieval failed: " + stage)
                        rendered = "".join(traceback.format_exception(error))
                        for value in (secret, token, "secret-response-body"):
                            self.assertNotIn(value, rendered)
                    else:
                        self.fail("invalid transport accepted")
                self.assertEqual(opener.open.call_count, len(results))

    def test_nonobject_and_excessive_nesting_rejected_before_jobs_request(self):
        class Response(io.BytesIO):
            status = 200

        for raw, reason in (
            (b"[]", "invalid API object"),
            (b'{"nested":' + b"[" * 40 + b"0" + b"]" * 40 + b"}",
             "API response exceeds nesting limit"),
        ):
            with self.subTest(reason=reason):
                opener = Mock()
                opener.open.return_value = Response(raw)
                with patch("tools.ci.github_run_evidence.build_opener", return_value=opener):
                    with self.assertRaisesRegex(EvidenceError, reason):
                        retrieve(POLICY, "fixture-token", now=NOW)
                opener.open.assert_called_once()

    def test_retrieve_exact_attempt_paths(self):
        class Response(io.BytesIO):
            status = 200

        run, jobs = fixture()
        opener = Mock()
        opener.open.side_effect = [Response(json.dumps(obj).encode()) for obj in (run, jobs)]
        with patch("tools.ci.github_run_evidence.build_opener", return_value=opener):
            self.assertEqual(retrieve(POLICY, "fixture-token", now=NOW), (4,))
        self.assertEqual([call.args[0].full_url for call in opener.open.call_args_list], [
            "https://api.github.com/repos/owner/repo/actions/runs/3",
            "https://api.github.com/repos/owner/repo/actions/runs/3/attempts/1/jobs?per_page=100",
        ])

    def test_job_binding(self):
        for key, value in (("run_id", 9), ("run_attempt", 2), ("head_sha", "b" * 40),
                           ("status", "in_progress"), ("conclusion", "skipped"),
                           ("name", "other")):
            run, jobs = fixture()
            jobs["jobs"][0][key] = value
            self.reject(run, jobs)

    def test_coverage_and_duplicate_jobs(self):
        run, jobs = fixture()
        jobs["total_count"] = 2
        self.reject(run, jobs)
        jobs["jobs"].append({**jobs["jobs"][0], "id": 5})
        self.reject(run, jobs)
        run, jobs = fixture()
        jobs["total_count"] = 101
        self.reject(run, jobs)

    def test_step_outcomes(self):
        for value in ("failure", "skipped", None):
            run, jobs = fixture()
            jobs["jobs"][0]["steps"][0]["conclusion"] = value
            self.reject(run, jobs)
        run, jobs = fixture()
        steps = jobs["jobs"][0]["steps"]
        steps.append(copy.deepcopy(steps[0]))
        self.reject(run, jobs)
        run, jobs = fixture()
        jobs["jobs"][0]["steps"] = []
        self.reject(run, jobs)


if __name__ == "__main__":
    unittest.main()
