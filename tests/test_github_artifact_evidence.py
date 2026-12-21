# SPDX-License-Identifier: Apache-2.0
import hashlib
import io
import unittest
from tools.ci.github_artifact_evidence import (
    ArtifactPolicy, MAX_ARCHIVE, verify_metadata, verify_archive, _signed_url, retrieve,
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


    def test_transport_credential_separation(self):
        from unittest.mock import patch, Mock
        from urllib.error import HTTPError
        import json

        class Response(io.BytesIO):
            status = 200

        api = Mock()
        storage = Mock()
        redirect = "https://artifact.blob.core.windows.net/archive?sig=fixture"
        api.open.side_effect = [
            Response(json.dumps(fixture()).encode()),
            HTTPError("https://api.github.com/fixture", 302, "redirect",
                      {"Location": redirect}, io.BytesIO()),
        ]
        storage.open.return_value = Response(ARCHIVE)
        with patch("tools.ci.github_artifact_evidence.build_opener",
                   side_effect=[api, storage]):
            self.assertEqual(retrieve(POLICY, "fixture-token"), DIGEST)
        for call in api.open.call_args_list:
            request = call.args[0]
            self.assertEqual(request.get_header("Authorization"), "Bearer fixture-token")
        request = storage.open.call_args.args[0]
        self.assertEqual(request.full_url, redirect)
        self.assertIsNone(request.get_header("Authorization"))
        self.assertIsNone(request.get_header("Cookie"))

    def test_metadata_redirect_is_rejected(self):
        from unittest.mock import patch, Mock
        from urllib.error import HTTPError

        api = Mock()
        api.open.side_effect = HTTPError("https://api.github.com/fixture", 302,
                                         "redirect", {"Location": "https://evil.test/"},
                                         io.BytesIO())
        with patch("tools.ci.github_artifact_evidence.build_opener", return_value=api):
            with self.assertRaises(EvidenceError):
                retrieve(POLICY, "fixture-token")
        self.assertEqual(api.open.call_count, 1)

    def test_redacted_transport_stage_diagnostics(self):
        from http.client import IncompleteRead
        from unittest.mock import Mock, patch
        from urllib.error import HTTPError, URLError
        import json
        import traceback

        class Response(io.BytesIO):
            status = 200

        class BrokenArchive(Response):
            def read(self, *args):
                raise IncompleteRead(b"secret-archive-body", 10)

        secret = "https://artifact.blob.core.windows.net/path?sig=secret-signed-url"
        token = "secret-bearer-token"

        def redirect():
            return HTTPError("https://api.github.com/fixture", 302, "redirect",
                             {"Location": secret}, io.BytesIO())

        def metadata():
            return Response(json.dumps(fixture()).encode())

        cases = [
            ("metadata_transport", [URLError(secret)], None),
            ("metadata_decode", [Response(b"{")], None),
            ("redirect_transport", [metadata(), URLError(secret)], None),
            ("archive_transport", [metadata(), redirect()], URLError(secret)),
            ("archive_read", [metadata(), redirect()], BrokenArchive(ARCHIVE)),
        ]
        for stage, api_results, archive_result in cases:
            with self.subTest(stage=stage):
                api, storage = Mock(), Mock()
                api.open.side_effect = api_results
                if isinstance(archive_result, Exception):
                    storage.open.side_effect = archive_result
                else:
                    storage.open.return_value = archive_result
                with patch("tools.ci.github_artifact_evidence.build_opener",
                           side_effect=[api, storage]):
                    try:
                        retrieve(POLICY, token)
                    except EvidenceError as error:
                        self.assertEqual(str(error), "artifact retrieval failed: " + stage)
                        rendered = "".join(traceback.format_exception(error))
                        for sensitive in (secret, token, "secret-archive-body"):
                            self.assertNotIn(sensitive, rendered)
                    else:
                        self.fail("transport failure was accepted")
                if stage in ("metadata_transport", "metadata_decode", "redirect_transport"):
                    storage.open.assert_not_called()


    def test_fresh_upload_retries_only_metadata_404(self):
        from unittest.mock import Mock, patch
        from urllib.error import HTTPError
        import json

        class Response(io.BytesIO):
            status = 200

        def http_error(status):
            return HTTPError("https://api.github.com/fixture", status,
                             "private diagnostic", {}, io.BytesIO(b"private body"))

        api, storage = Mock(), Mock()
        redirect = "https://artifact.blob.core.windows.net/archive?sig=fixture"
        api.open.side_effect = [
            http_error(404), http_error(404),
            Response(json.dumps(fixture()).encode()),
            HTTPError("https://api.github.com/fixture", 302, "redirect",
                      {"Location": redirect}, io.BytesIO()),
        ]
        storage.open.return_value = Response(ARCHIVE)
        with patch("tools.ci.github_artifact_evidence.build_opener",
                   side_effect=[api, storage]), patch(
                       "tools.ci.github_artifact_evidence.time.sleep") as sleep:
            self.assertEqual(retrieve(POLICY, "fixture-token", just_uploaded=True), DIGEST)
            self.assertEqual([call.args[0] for call in sleep.call_args_list], [1, 2])
        self.assertEqual(api.open.call_count, 4)

    def test_metadata_retry_is_bounded_and_opt_in(self):
        from unittest.mock import Mock, patch
        from urllib.error import HTTPError

        for status, fresh, attempts in ((404, True, 5), (404, False, 1),
                                        (403, True, 1), (429, True, 1),
                                        (500, True, 1)):
            with self.subTest(status=status, fresh=fresh):
                api = Mock()
                api.open.side_effect = [
                    HTTPError("https://api.github.com/fixture", status, "private",
                              {}, io.BytesIO(b"private body"))
                    for _ in range(attempts)
                ]
                with patch("tools.ci.github_artifact_evidence.build_opener",
                           return_value=api), patch(
                               "tools.ci.github_artifact_evidence.time.sleep") as sleep:
                    with self.assertRaisesRegex(EvidenceError,
                                                f"metadata_transport .HTTP {status}."):
                        retrieve(POLICY, "fixture-token", just_uploaded=fresh)
                self.assertEqual(api.open.call_count, attempts)
                self.assertEqual(sleep.call_count, attempts - 1)

    def test_fresh_upload_does_not_retry_identity_mismatch(self):
        from unittest.mock import Mock, patch
        import json

        class Response(io.BytesIO):
            status = 200

        api = Mock()
        metadata = fixture()
        metadata["id"] = 999
        api.open.return_value = Response(json.dumps(metadata).encode())
        with patch("tools.ci.github_artifact_evidence.build_opener",
                   return_value=api), patch(
                       "tools.ci.github_artifact_evidence.time.sleep") as sleep:
            with self.assertRaisesRegex(EvidenceError, "artifact mismatch: id"):
                retrieve(POLICY, "fixture-token", just_uploaded=True)
        self.assertEqual(api.open.call_count, 1)
        sleep.assert_not_called()


if __name__ == "__main__":
    unittest.main()
