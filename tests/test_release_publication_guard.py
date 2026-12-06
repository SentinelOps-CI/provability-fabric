# SPDX-License-Identifier: Apache-2.0
"""Static regression checks for the interim GHCR version-tag publication fence.

These tests inspect workflow source. They do not execute GitHub Actions, prove
GitHub event identity, or establish publication authorization.
"""
import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MULTIARCH = ROOT / ".github/workflows/multiarch-build.yaml"
RELEASE = ROOT / ".github/workflows/release.yaml"
GUARD_CONDITION = "if: " + "$" + "{{ startsWith(github.ref, 'refs/tags/v') }}"


class ReleasePublicationGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.multiarch = MULTIARCH.read_text(encoding="utf-8")
        cls.release = RELEASE.read_text(encoding="utf-8")

    def section(self, name, following):
        pattern = rf"(?ms)^  {re.escape(name)}:\n(.*?)^  {re.escape(following)}:\n"
        match = re.search(pattern, self.multiarch)
        self.assertIsNotNone(match, f"missing or reordered {name}/{following} jobs")
        return match.group(1)

    def test_tag_guard_blocks_before_matrix_resolution(self):
        resolve = self.section("resolve-matrix", "build")
        steps = re.findall(r"(?m)^      - name: (.+)$", resolve)
        self.assertGreaterEqual(len(steps), 2)
        self.assertEqual(steps[0], "Refuse version-tagged image publication")
        self.assertEqual(steps[1], "Write matrix JSON")
        guard = re.search(
            r"(?ms)^      - name: Refuse version-tagged image publication\n"
            r"(.*?)(?=^      - name: |\Z)",
            resolve,
        )
        self.assertIsNotNone(guard)
        self.assertIn("        " + GUARD_CONDITION, guard.group(1))
        self.assertRegex(guard.group(1), r"(?m)^          exit 1$")
        self.assertNotIn("continue-on-error", resolve)
        # The guard tests github.ref alone, covering both push and dispatch
        # on a version-tag reference. Branch-based publishing is out of scope.
        self.assertNotIn("github.event_name", guard.group(1))

    def test_publish_jobs_depend_on_failing_matrix_job(self):
        build = self.section("build", "merge-manifests")
        manifests = self.section("merge-manifests", "security-scan")
        self.assertRegex(build, r"(?m)^    needs: resolve-matrix$")
        self.assertIn("push: " + "$" + "{{ github.event_name != 'pull_request' }}", build)
        self.assertRegex(manifests, r"(?m)^    needs: \[resolve-matrix, build\]$")
        self.assertNotRegex(build, r"(?m)^    if:.*always\(")
        self.assertNotRegex(manifests, r"(?m)^    if:.*always\(")

    def test_release_contract_runs_when_publication_guard_changes(self):
        self.assertIn('".github/workflows/multiarch-build.yaml"', self.release)
        self.assertIn('"tests/test_release_publication_guard.py"', self.release)
        self.assertIn(
            "python3 -m unittest discover -s tests -p test_release_publication_guard.py -v",
            self.release,
        )


if __name__ == "__main__":
    unittest.main()
