# SPDX-License-Identifier: Apache-2.0
import hashlib
import io
import unittest
from tools.ci.github_artifact_evidence import (
    ArtifactPolicy, MAX_ARCHIVE, verify_metadata, verify_archive, _signed_url,
)
from tools.ci.github_run_evidence import EvidenceError

ARCHIVE = b"fixture archive bytes"
DIGEST = hashlib.sha256(ARCHIVE).hexdigest()
POLICY = ArtifactPolicy("owner/repo", 1, 2, 3, "evidence", "main", "a" * 40, DIGEST)


def fixture():
    return dict(id=3, name="evidence", expired=False, digest="sha256:" + DIGEST,
                size_in_bytes=len(ARCHIVE), workflow_run=dict(
                    id=2, repository_id=1, head_repository_id=1,
                    head_branch="main", head_sha="a" * 40))


class ArtifactEvidenceTests(unittest.TestCase):
    def test_valid_metadata_and_bytes(self):
        size = verify_metadata(POLICY, fixture())
        self.assertEqual(verify_archive(POLICY, size, io.BytesIO(ARCHIVE)), DIGEST)

    def test_metadata_rejects_wrong_identity(self):
        for key, value in (("id", True), ("id", 4), ("name", "other"),
                           ("expired", True), ("expired", 0), ("digest", None),
                           ("digest", "sha256:" + "b" * 64), ("size_in_bytes", 0),
                           ("size_in_bytes", True), ("size_in_bytes", MAX_ARCHIVE + 1)):
            with self.subTest(key=key, value=value):
                metadata = fixture()
                metadata[key] = value
                with self.assertRaises(EvidenceError):
                    verify_metadata(POLICY, metadata)

    def test_run_binding(self):
        for key, value in (("id", 3), ("repository_id", 9), ("head_repository_id", 9),
                           ("head_branch", "other"), ("head_sha", "b" * 40)):
            with self.subTest(key=key):
                metadata = fixture()
                metadata["workflow_run"][key] = value
                with self.assertRaises(EvidenceError):
                    verify_metadata(POLICY, metadata)
        metadata = fixture()
        del metadata["workflow_run"]
        with self.assertRaises(EvidenceError):
            verify_metadata(POLICY, metadata)

    def test_byte_mutation_truncation_and_extension(self):
        for data in (b"x" + ARCHIVE[1:], ARCHIVE[:-1], ARCHIVE + b"x", b""):
            with self.subTest(data=data):
                with self.assertRaises(EvidenceError):
                    verify_archive(POLICY, len(ARCHIVE), io.BytesIO(data))

    def test_redirect_origin_boundary(self):
        url = "https://artifact.blob.core.windows.net/path?sig=example"
        self.assertEqual(_signed_url(url), url)
        for value in (None, "http://artifact.blob.core.windows.net/path",
                      "https://artifact.blob.core.windows.net.evil.test/path",
                      "https://artifact.blob.core.windows.net@evil.test/path",
                      "https://evil.test/path", "https://artifact.blob.core.windows.net:444/path",
                      "https://user@artifact.blob.core.windows.net/path",
                      "https://artifact.blob.core.windows.net/path#fragment",
                      "https://artifact.blob.core.windows.net/path\n"):
            with self.subTest(value=value):
                with self.assertRaises(EvidenceError):
                    _signed_url(value)


if __name__ == "__main__":
    unittest.main()
