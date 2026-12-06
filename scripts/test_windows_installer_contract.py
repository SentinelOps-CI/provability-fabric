"""Exercise the native installer exit contract with compiled tool fixtures.

The real CLI and installer are separately exercised by the Windows workflow.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent
SUCCESS = "PASS: selected native development installation steps"
STUB = r'''package main
import (
    "fmt"
    "os"
    "path/filepath"
    "strings"
)
func main() {
    tool := strings.TrimSuffix(strings.ToLower(filepath.Base(os.Args[0])), ".exe")
    failure := os.Getenv("PF_FIXTURE_FAILURE")
    cwd, err := os.Getwd()
    if err != nil { panic(err) }
    log, err := os.OpenFile(os.Getenv("PF_FIXTURE_LOG"), os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0600)
    if err != nil { panic(err) }
    fmt.Fprintln(log, tool, strings.Join(os.Args[1:], " "))
    if err := log.Close(); err != nil { panic(err) }
    if failure == tool { os.Exit(7) }
    if tool != "go" { return }
    if failure == "specdoc" && filepath.Base(cwd) == "specdoc" { os.Exit(8) }
    if failure == "no-output" { return }
    for i := 1; i+1 < len(os.Args); i++ {
        if os.Args[i] == "-o" {
            if failure == "empty-output" {
                if err := os.WriteFile(os.Args[i+1], nil, 0600); err != nil { panic(err) }
            } else {
                if err := os.WriteFile(os.Args[i+1], []byte("new fixture"), 0600); err != nil { panic(err) }
            }
            return
        }
    }
    os.Exit(9)
}
'''
SMOKE = r'''@echo off
if not "%~1"=="--minimal" exit /b 99
if not exist "core\cli\pf\pf.exe" exit /b 98
if "%PF_FIXTURE_FAILURE%"=="smoke" exit /b 7
exit /b 0
'''


@unittest.skipUnless(os.name == "nt", "requires native Windows cmd.exe")
class WindowsInstallerContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workspace = tempfile.TemporaryDirectory(prefix="pf installer fixture ")
        cls.addClassCleanup(cls.workspace.cleanup)
        root = Path(cls.workspace.name)
        source = root / "main.go"
        source.write_text(STUB, encoding="utf-8")
        cls.binary = root / "fixture.exe"
        subprocess.run(["go", "build", "-o", str(cls.binary), str(source)],
                       cwd=root, env=dict(os.environ, GOWORK="off"),
                       check=True, timeout=180)

    def run_case(self, mode="--minimal", failure="", missing=(), extra=()):
        with tempfile.TemporaryDirectory(prefix="pf native installer ") as directory:
            root = Path(directory)
            for name in ("scripts", "core/cli/pf", "cmd/specdoc",
                         "spec-templates/v1/proofs", "tests/integration",
                         "console", "bundles/test-agent", "tools", "scratch space"):
                (root / name).mkdir(parents=True)
            shutil.copyfile(SCRIPTS / "install.bat", root / "scripts/install.bat")
            (root / "scripts/test-new-user.bat").write_text(SMOKE, encoding="ascii")
            (root / "cmd/specdoc/main.go").write_text("fixture")
            (root / "tests/integration/requirements.txt").write_text("fixture")
            (root / "console/package.json").write_text("{}")
            binary = root / "core/cli/pf/pf.exe"
            binary.write_bytes(b"stale")
            sentinel = root / "bundles/test-agent/user.txt"
            sentinel.write_text("preserve")
            scratch = root / "scratch space"
            tools = root / "tools"
            log = root / "commands.log"
            log.touch()
            for tool in ("go", "cargo", "python", "node", "npm", "lake"):
                if tool not in missing:
                    shutil.copyfile(self.binary, tools / (tool + ".exe"))
            system32 = Path(os.environ["SystemRoot"]) / "System32"
            env = dict(os.environ, PATH=os.pathsep.join((str(tools), str(system32))),
                       TEMP=str(scratch), TMP=str(scratch), INSTALL_MODE="minimal",
                       PF_FIXTURE_FAILURE=failure, PF_FIXTURE_LOG=str(log))
            result = subprocess.run(
                [str(system32 / "cmd.exe"), "/d", "/c", r"scripts\install.bat", mode, *extra],
                cwd=root, env=env, capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=45)
            self.assertEqual(sentinel.read_text(), "preserve")
            self.assertEqual(list(scratch.iterdir()), [])
            if failure in ("go", "no-output", "empty-output") or "go" in missing:
                self.assertEqual(binary.read_bytes(), b"stale")
            return result, log.read_text()

    def assert_pass(self, **kwargs):
        result, _ = self.run_case(**kwargs)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(SUCCESS, result.stdout)

    def assert_fail(self, **kwargs):
        result, log = self.run_case(**kwargs)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn(SUCCESS, result.stdout)
        return log

    def test_positive_modes(self):
        for mode in ("--minimal", "--standard", "--full"):
            with self.subTest(mode=mode):
                self.assert_pass(mode=mode)
        self.assert_pass(mode="--full", missing=("node", "lake"))

    def test_failures(self):
        for mode, failure in (
            ("--minimal", "go"), ("--minimal", "no-output"),
            ("--minimal", "empty-output"), ("--minimal", "specdoc"),
            ("--minimal", "smoke"), ("--standard", "cargo"),
            ("--standard", "lake"), ("--full", "python"), ("--full", "npm"),
        ):
            with self.subTest(mode=mode, failure=failure):
                self.assert_fail(mode=mode, failure=failure)

    def test_missing_tools(self):
        for mode, tool in (("--minimal", "go"), ("--standard", "cargo"),
                           ("--full", "python"), ("--full", "npm")):
            with self.subTest(mode=mode, missing=tool):
                self.assert_fail(mode=mode, missing=(tool,))

    def test_invalid_arguments(self):
        for mode, extra in (("--invalid", ()), ("--minimal", ("extra",))):
            with self.subTest(mode=mode, extra=extra):
                self.assertEqual(self.assert_fail(mode=mode, extra=extra), "")


if __name__ == "__main__":
    unittest.main()
