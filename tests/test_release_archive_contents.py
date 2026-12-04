# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import hashlib
import io
import stat
import unittest
import warnings
import zipfile

from tools.ci.github_artifact_evidence import ArtifactPolicy
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_archive_contents import (
    MemberPolicy, verify_contents, MAX_MEMBER, validate_members,
)


def member(name, data):
    return MemberPolicy(name, len(data), hashlib.sha256(data).hexdigest())


def archive_for(entries, *, compression=zipfile.ZIP_DEFLATED, comment=b""):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=compression) as z:
        z.comment = comment
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", UserWarning)
            for name, data in entries:
                z.writestr(name, data)
    return buf.getvalue()


def policy_for(raw):
    return ArtifactPolicy("owner/repo", 1, 2, 3, "fixture", "main",
                          "a" * 40, hashlib.sha256(raw).hexdigest())


class ArchiveContentsTests(unittest.TestCase):
    def setUp(self):
        self.members = (member("report.json", b"{}"), member("nested/result.txt", b"PASS\n"))
        self.entries = [("report.json", b"{}"), ("nested/result.txt", b"PASS\n")]
        self.raw = archive_for(self.entries)

    def verify(self, raw, members=None):
        return verify_contents(policy_for(raw), self.members if members is None else members, raw)

    def test_exact_inventory_and_contents(self):
        for compression in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED):
            actual = self.verify(archive_for(self.entries[::-1], compression=compression))
            self.assertEqual([(v.name, v.data, v.sha256) for v in actual],
                             [(m.name, data, m.sha256) for m, (_, data) in zip(self.members, self.entries)])

    def test_digest_checked_even_with_valid_members(self):
        with self.assertRaises(EvidenceError):
            verify_contents(replace(policy_for(self.raw), sha256="0" * 64), self.members, self.raw)

    def test_missing_extra_duplicate_and_alias(self):
        for entries in (self.entries[:1], self.entries + [("extra", b"x")],
                        [self.entries[0], self.entries[0]],
                        [("REPORT.json", b"{}"), self.entries[1]]):
            with self.subTest(entries=entries), self.assertRaises(EvidenceError):
                self.verify(archive_for(entries))

    def test_rehashed_bad_content_still_rejected(self):
        for entries in ([("report.json", b"[]"), self.entries[1]],
                        [("report.json", b"{"), self.entries[1]],
                        [("report.json", b"{}\n"), self.entries[1]]):
            with self.subTest(entries=entries), self.assertRaises(EvidenceError):
                self.verify(archive_for(entries))

    def test_unsafe_names_and_special_entries(self):
        for name in ("../report.json", "/report.json", "nested\\result.txt",
                     "nested//result.txt", "report.json.", "C:/report.json",
                     "nested/../report.json", "nested/"):
            with self.subTest(name=name), self.assertRaises(EvidenceError):
                self.verify(archive_for([(name, b"{}"), self.entries[1]]))
        symlink = zipfile.ZipInfo("report.json")
        symlink.create_system = 3
        symlink.external_attr = (stat.S_IFLNK | 0o777) << 16
        with self.assertRaises(EvidenceError):
            self.verify(archive_for([(symlink, b"{}"), self.entries[1]]))

    def test_invalid_policy_and_bounds(self):
        for members in ((), list(self.members), (self.members[0], self.members[0]),
                        (self.members[0], member("REPORT.json", b"{}")),
                        (replace(self.members[0], size=MAX_MEMBER + 1),),
                        (replace(self.members[0], size=True),),
                        (replace(self.members[0], sha256="invalid"),)):
            with self.subTest(members=members), self.assertRaises(EvidenceError):
                validate_members(members)

    def test_layout_truncation_and_unsupported_compression(self):
        for raw in (self.raw[:-1], self.raw + b"x", b"prefix" + self.raw,
                    archive_for(self.entries, comment=b"hidden"),
                    archive_for(self.entries, compression=zipfile.ZIP_BZIP2)):
            with self.subTest(raw=raw[:20]), self.assertRaises(EvidenceError):
                self.verify(raw)


if __name__ == "__main__":
    unittest.main()
