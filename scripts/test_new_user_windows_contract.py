"""Native cmd.exe smoke contract tests using a compiled synthetic CLI.

Run on Windows with Go installed. These fixtures test orchestration, not pf.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("test-new-user.bat")
REQUIRED = ("spec.yaml", "spec.md", "proofs/Spec.lean", "proofs/lakefile.lean")
STUB = r'''package main

import (
    "archive/tar"
    "compress/gzip"
    "os"
    "path/filepath"
)

func check(err error) {
    if err != nil { panic(err) }
}

func main() {
    fail := os.Getenv("PF_FIXTURE_FAILURE")
    files := []string{"spec.yaml", "spec.md", "proofs/Spec.lean", "proofs/lakefile.lean"}
    switch os.Args[1] {
    case "--help":
        if fail == "help" { os.Exit(7) }
    case "init":
        for _, name := range files {
            if fail == "file" && name == "spec.md" { continue }
            path := filepath.Join("bundles", os.Args[2], name)
            check(os.MkdirAll(filepath.Dir(path), 0755))
            data := []byte("fixture\n")
            if fail == "empty" && name == "spec.md" { data = nil }
            check(os.WriteFile(path, data, 0644))
        }
        if fail == "init" { os.Exit(8) }
    case "bundle":
        if len(os.Args) != 6 || os.Args[2] != "pack" || os.Args[4] != "-o" { os.Exit(99) }
        if fail == "pack" { os.Exit(9) }
        if fail == "absent" { return }
        if fail == "corrupt" {
            check(os.WriteFile(os.Args[5], []byte("bad archive"), 0644))
            return
        }
        f, err := os.Create(os.Args[5]); check(err)
        gz := gzip.NewWriter(f)
        tw := tar.NewWriter(gz)
        for _, name := range files {
            if fail == "member" && name == "spec.md" { continue }
            data, err := os.ReadFile(filepath.Join(os.Args[3], name)); check(err)
            if fail == "backslash" { name = filepath.FromSlash(name) }
            check(tw.WriteHeader(&tar.Header{Name:name, Mode:0644, Size:int64(len(data))}))
            _, err = tw.Write(data); check(err)
        }
        check(tw.Close()); check(gz.Close()); check(f.Close())
    default:
        os.Exit(99)
    }
}
'''


@unittest.skipUnless(os.name == "nt", "requires native Windows cmd.exe")
class WindowsSmokeContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workspace = tempfile.TemporaryDirectory(prefix="pf fixture ")
        cls.addClassCleanup(cls.workspace.cleanup)
        root = Path(cls.workspace.name)
        source = root / "main.go"
        source.write_text(STUB, encoding="utf-8")
        cls.binary = root / "pf.exe"
        subprocess.run(
            ["go", "build", "-o", str(cls.binary), str(source)],
            cwd=root, env=dict(os.environ, GOWORK="off"), check=True, timeout=180,
        )

    def run_case(self, failure="", mode="--minimal", extra=()):
        with tempfile.TemporaryDirectory(prefix="pf smoke ") as directory:
            root = Path(directory)
            script = root / "scripts/test-new-user.bat"
            script.parent.mkdir()
            shutil.copyfile(SCRIPT, script)
            for name in REQUIRED:
                path = root / "spec-templates/v1" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("fixture\n", encoding="utf-8")
            binary = root / "core/cli/pf/pf.exe"
            binary.parent.mkdir(parents=True)
            if failure != "cli":
                shutil.copyfile(self.binary, binary)
            sentinel = root / "bundles/test-new-user-agent/user.txt"
            sentinel.parent.mkdir(parents=True)
            sentinel.write_text("preserve me", encoding="utf-8")
            scratch = root / "scratch space"
            scratch.mkdir()
            stale = scratch / "test-new-user-agent.tar.gz"
            stale.write_text("preserve stale archive", encoding="utf-8")
            env = dict(os.environ, PF_FIXTURE_FAILURE=failure, TEMP=str(scratch), TMP=str(scratch), TEST_MODE="minimal")
            result = subprocess.run(
                ["cmd.exe", "/d", "/c", r"scripts\test-new-user.bat", mode, *extra],
                cwd=root, env=env, capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=30,
            )
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "preserve me")
            self.assertEqual(stale.read_text(encoding="utf-8"), "preserve stale archive")
            self.assertEqual(list(scratch.iterdir()), [stale])
            return result

    def test_success(self):
        for mode, failure in (("--minimal", ""), ("--standard", ""), ("--full", ""), ("--minimal", "backslash")):
            with self.subTest(mode=mode, fixture=failure):
                result = self.run_case(failure, mode)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("PASS: required native Windows CLI smoke checks", result.stdout)

    def test_failures(self):
        for failure in ("cli", "help", "init", "file", "empty", "pack", "absent", "corrupt", "member"):
            with self.subTest(failure=failure):
                result = self.run_case(failure)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn("PASS: required native Windows CLI smoke checks", result.stdout)

    def test_invalid_arguments(self):
        for mode, extra in (("--invalid", ()), ("--minimal", ("unexpected",))):
            with self.subTest(mode=mode, extra=extra):
                result = self.run_case(mode=mode, extra=extra)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("PASS: required native Windows CLI smoke checks", result.stdout)


if __name__ == "__main__":
    unittest.main()
