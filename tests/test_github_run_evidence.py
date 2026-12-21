# SPDX-License-Identifier: Apache-2.0
import copy
from datetime import datetime, timedelta, timezone
import unittest
from tools.ci.github_run_evidence import EvidenceError, Policy, verify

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
