# SPDX-License-Identifier: Apache-2.0
"""Verify an explicitly pinned, bounded ZIP member inventory; never approve release.

Expected member hashes and sizes must come from an independent trusted policy,
not from the archive being assessed. No filesystem extraction is performed.
Only a deliberately narrow ordinary ZIP profile is supported.
"""
from dataclasses import dataclass
import hashlib
import hmac
import io
import re
import stat
import struct
import zipfile
import zlib

from tools.ci.github_artifact_evidence import ArtifactPolicy, MAX_ARCHIVE
from tools.ci.github_run_evidence import EvidenceError, _check

MAX_FILES = 128
MAX_MEMBER = 16 * 1024 * 1024
MAX_EXPANDED = 64 * 1024 * 1024
_SEGMENT = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]{0,127}\Z")


def _valid_name(name):
    return (type(name) is str and 0 < len(name) <= 512
            and all(_SEGMENT.fullmatch(part) and not part.endswith(".")
                    for part in name.split("/")))


@dataclass(frozen=True)
class MemberPolicy:
    name: str
    size: int
    sha256: str


@dataclass(frozen=True)
class VerifiedMember:
    name: str
    data: bytes
    sha256: str


def validate_members(members):
    _check(type(members) is tuple and 0 < len(members) <= MAX_FILES,
           "invalid member policy count")
    seen = set()
    total = 0
    for member in members:
        _check(type(member) is MemberPolicy and _valid_name(member.name),
               "invalid member policy name")
        _check(member.name.lower() not in seen, "duplicate member policy")
        seen.add(member.name.lower())
        _check(type(member.size) is int and 0 <= member.size <= MAX_MEMBER,
               "invalid member policy size")
        _check(type(member.sha256) is str and
               re.fullmatch(r"[0-9a-f]{64}", member.sha256), "invalid member digest")
        total += member.size
    _check(total <= MAX_EXPANDED, "expanded member policy exceeds limit")


def verify_contents(artifact, members, archive):
    """Verify exact archive identity, then exact safe member set and bytes.

    Reject comments, ZIP64, multidisk, prefix/trailing data, directories,
    encrypted/special entries, unknown compression and ambiguous names.
    The returned immutable bytes are suitable for separate semantic verifiers.
    """
    _check(type(artifact) is ArtifactPolicy, "invalid archive policy")
    artifact.validate()
    validate_members(members)
    _check(type(archive) is bytes and 22 <= len(archive) <= MAX_ARCHIVE,
           "invalid archive size")
    _check(hmac.compare_digest(hashlib.sha256(archive).hexdigest(), artifact.sha256),
           "archive digest mismatch")
    # Bound the central directory entry count before the ZIP parser allocates
    # objects. This profile accepts no comments, ZIP64 or split archives.
    sig, disk, cd_disk, disk_count, count, cd_size, cd_start, comment = struct.unpack(
        "<4s4H2IH", archive[-22:])
    _check(sig == b"PK\x05\x06" and disk == cd_disk == comment == 0
           and disk_count == count == len(members)
           and cd_start + cd_size == len(archive) - 22
           and archive[:4] == b"PK\x03\x04", "unsupported ZIP layout")
    expected = {member.name: member for member in members}
    try:
        with zipfile.ZipFile(io.BytesIO(archive), "r") as z:
            infos = z.infolist()
            _check(len(infos) == count and not z.comment, "invalid ZIP inventory")
            names = set()
            for info in infos:
                name = info.orig_filename
                _check(_valid_name(name) and name == info.filename
                       and name not in names and name in expected,
                       "unexpected or ambiguous archive member")
                names.add(name)
                mode = stat.S_IFMT(info.external_attr >> 16) if info.create_system == 3 else 0
                _check(not info.is_dir() and mode in (0, stat.S_IFREG)
                       and not (info.external_attr & 0x10)
                       and not (info.flag_bits & (1 | 64))
                       and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                       and not info.comment,
                       "unsupported archive member type")
                _check(info.file_size == expected[name].size and
                       0 <= info.compress_size <= len(archive),
                       "archive member size mismatch")
            _check(names == set(expected), "incomplete archive inventory")
            _check(min(info.header_offset for info in infos) == 0,
                   "archive contains prefix data")
            result = []
            # Preserve trusted policy order; no names are used as filesystem paths.
            for member in members:
                with z.open(member.name) as stream:
                    data = stream.read(member.size + 1)
                    _check(len(data) == member.size and stream.read(1) == b"",
                           "archive member length mismatch")
                digest = hashlib.sha256(data).hexdigest()
                _check(hmac.compare_digest(digest, member.sha256), "archive member digest mismatch")
                result.append(VerifiedMember(member.name, data, digest))
            return tuple(result)
    except EvidenceError:
        raise
    except (zipfile.BadZipFile, RuntimeError, OSError, ValueError, EOFError,
            NotImplementedError, zlib.error, struct.error, OverflowError):
        raise EvidenceError("archive content decoding failed") from None
