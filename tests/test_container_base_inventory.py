# SPDX-License-Identifier: Apache-2.0
import hashlib
import importlib.util
from pathlib import Path
import tempfile
import subprocess
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("container_base_inventory",
    Path(__file__).resolve().parents[1] / "scripts/ci/container_base_inventory.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class ContainerBaseInventoryTests(unittest.TestCase):
    def test_stage_and_scratch_are_not_external_bases(self):
        rows = MODULE.parse_dockerfile("Dockerfile",
            "FROM node:22 AS builder\nFROM builder AS extra\nFROM scratch\nFROM alpine:3\n")
        self.assertEqual([r["reference"] for r in rows], ["node:22", "alpine:3"])

    def test_dynamic_reference_is_not_silently_ignored(self):
        for line in ("FROM $BASE", "FROM node@sha256:bad", "FROM node AS a extra"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                MODULE.parse_dockerfile("Dockerfile", line)

    def test_exact_digest_and_display_newline(self):
        raw = b'{"schemaVersion":2}'
        digest = "sha256:" + hashlib.sha256(raw).hexdigest()
        self.assertEqual(MODULE.manifest_bytes(raw, digest), raw)
        self.assertEqual(MODULE.manifest_bytes(raw+b"\n", digest), raw)
        with self.assertRaises(ValueError):
            MODULE.manifest_bytes(raw+b" ", digest)

    def test_resolve_immutable_bytes_and_platform_descriptor(self):
        child = "sha256:" + "a"*64
        raw = ('{"schemaVersion":2,"manifests":[{"digest":"'+child+
               '","platform":{"os":"linux","architecture":"amd64"}}]}').encode()
        digest = "sha256:" + hashlib.sha256(raw).hexdigest()
        summary = ("Name: docker.io/library/node:22\nDigest: "+digest+"\n").encode()
        with tempfile.TemporaryDirectory() as temp, patch.object(MODULE, "command", side_effect=[summary, raw]) as cmd:
            result = MODULE.inspect_reference(Path(temp), "node:22", Path(temp))
            self.assertEqual(result["digest"], digest)
            self.assertEqual(result["platform_descriptors"][0]["digest"], child)
            self.assertEqual((Path(temp)/result["manifest_file"]).read_bytes(), raw)
            self.assertEqual(cmd.call_args_list[1].args[0][-1], "node:22@"+digest)

    def test_registry_failure_categories_never_expose_raw_output(self):
        for message, expected in (
            (b"manifest unknown secret URL", "manifest_missing"),
            (b"401 unauthorized secret token", "registry_authentication"),
            (b"429 too many requests", "registry_rate_limit"),
            (b"lookup registry: i/o timeout", "registry_network"),
            (b"unrecognized sensitive text", "registry_command_failed"),
        ):
            error = subprocess.CalledProcessError(1, ["docker"], stderr=message)
            self.assertEqual(MODULE.classify_failure(error), expected)
        self.assertEqual(MODULE.classify_failure(subprocess.TimeoutExpired(["docker"], 1)), "command_timeout")

    def test_pin_mismatch_rejects_before_fetch(self):
        digest = "sha256:"+"a"*64
        with tempfile.TemporaryDirectory() as temp, patch.object(MODULE, "command",
                return_value=("Digest: "+digest+"\n").encode()) as cmd:
            with self.assertRaises(ValueError):
                MODULE.inspect_reference(Path(temp), "node@sha256:"+"b"*64, Path(temp))
            self.assertEqual(cmd.call_count, 1)


if __name__ == "__main__":
    unittest.main()
