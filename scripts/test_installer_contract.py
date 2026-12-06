"""Fixture controls for installer orchestration; no real toolchain build claimed."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent
STUB = r'''#!/bin/bash
set -eu
tool=${0##*/}
printf '%s %s\n' "$tool" "$*" >> "$FIXTURE_LOG"
case "$tool" in
    go)
        [[ "$FAIL_AT" != go ]] || exit 7
        if [[ "$PWD" == */cmd/specdoc && "$FAIL_AT" == specdoc ]]; then exit 8; fi
        if [[ "$FAIL_AT" == no-output ]]; then exit 0; fi
        while [[ $# -gt 0 ]]; do
            if [[ "$1" == -o ]]; then
                printf '#!/bin/sh\nexit 0\n' > "$2"
                chmod +x "$2"
                exit 0
            fi
            shift
        done
        exit 9 ;;
    cargo|lake)
        [[ "$FAIL_AT" != "$tool" ]] ;;
    python3)
        if [[ "$FAIL_AT" == python && "$*" == *"-r "* ]]; then exit 10; fi ;;
    npm)
        if [[ "$FAIL_AT" == npm && "$1" != run ]]; then exit 11; fi
        if [[ "$FAIL_AT" == prisma && "$1" == run ]]; then exit 12; fi ;;
    node) exit 0 ;;
    *) exit 99 ;;
esac
'''
SMOKE = r'''#!/bin/bash
set -eu
[[ "$1" == --minimal ]]
[[ -x core/cli/pf/pf ]]
[[ "$FAIL_AT" != smoke ]]
'''
SUCCESS = "PASS: selected development"


class InstallerContract(unittest.TestCase):
    def run_case(self, script, arg, failure="", missing=()):
        with tempfile.TemporaryDirectory(prefix="pf installer ") as directory:
            root = Path(directory).resolve()
            scripts = root / "scripts"
            scripts.mkdir()
            for name in ("install.sh", "install-dev.sh"):
                shutil.copyfile(SCRIPTS / name, scripts / name)
            (scripts / "test-new-user.sh").write_text(SMOKE)
            (scripts / "go-work-init.sh").write_text("#!/bin/bash\nexit 0\n")
            for relative in (
                "core/cli/pf", "cmd/specdoc", "spec-templates/v1/proofs",
                "tests/integration", "console", "runtime/ledger",
                "bundles/test-agent", "scratch", "tools",
            ):
                (root / relative).mkdir(parents=True, exist_ok=True)
            (root / "cmd/specdoc/main.go").write_text("fixture\n")
            (root / "tests/integration/requirements.txt").write_text("fixture\n")
            (root / "console/package.json").write_text("{}")
            (root / "runtime/ledger/package.json").write_text('{"scripts":{"prisma:generate":"fixture"}}')
            sentinel = root / "bundles/test-agent/user.txt"
            sentinel.write_text("preserve")
            binary = root / "core/cli/pf/pf"
            binary.write_text("stale")
            binary.chmod(0o755)
            scratch = root / "scratch"
            tools = root / "tools"
            log = root / "commands.log"
            log.touch()
            for name in ("bash", "dirname", "mktemp", "rm", "mkdir", "mv", "chmod", "tr", "grep"):
                source = shutil.which(name)
                self.assertIsNotNone(source, name)
                (tools / name).symlink_to(source)
            for name in ("go", "cargo", "lake", "python3", "npm", "node"):
                if name not in missing:
                    path = tools / name
                    path.write_text(STUB)
                    path.chmod(0o755)
            env = dict(os.environ, PATH=str(tools), TMPDIR=str(scratch),
                       FAIL_AT=failure, FIXTURE_LOG=str(log), INSTALL_MODE="minimal")
            result = subprocess.run(["bash", str(scripts / script), arg], cwd=scratch,
                                    env=env, capture_output=True, text=True, timeout=30)
            self.assertEqual(sentinel.read_text(), "preserve")
            self.assertEqual(list(scratch.iterdir()), [])
            if failure in ("go", "no-output") and script == "install.sh":
                self.assertEqual(binary.read_text(), "stale")
            return result, log.read_text()

    def assert_pass(self, script, arg, **kwargs):
        result, _ = self.run_case(script, arg, **kwargs)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(SUCCESS, result.stdout)

    def assert_fail(self, script, arg, **kwargs):
        result, log = self.run_case(script, arg, **kwargs)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn(SUCCESS, result.stdout)
        return log

    def test_install_success(self):
        for mode in ("minimal", "standard", "full"):
            with self.subTest(mode=mode):
                self.assert_pass("install.sh", "--" + mode)
        self.assert_pass("install.sh", "--full", missing=("node", "lake"))

    def test_install_failures(self):
        for mode, failure in (
            ("minimal", "go"), ("minimal", "no-output"), ("minimal", "specdoc"),
            ("minimal", "smoke"), ("standard", "cargo"), ("standard", "lake"),
            ("full", "python"), ("full", "npm"),
        ):
            with self.subTest(mode=mode, failure=failure):
                self.assert_fail("install.sh", "--" + mode, failure=failure)
        for mode, tool in (("minimal", "go"), ("standard", "cargo"), ("full", "python3"), ("full", "npm")):
            with self.subTest(mode=mode, missing=tool):
                self.assert_fail("install.sh", "--" + mode, missing=(tool,))
        self.assert_fail("install.sh", "--invalid")

    def test_scoped_install(self):
        for scope in ("go", "node", "python", "rust", "all", "go,node"):
            with self.subTest(scope=scope):
                self.assert_pass("install-dev.sh", "--scope=" + scope)
        for scope, failure in (("go", "go"), ("node", "npm"), ("node", "prisma"), ("python", "python"), ("rust", "cargo"), ("all", "cargo")):
            with self.subTest(scope=scope, failure=failure):
                self.assert_fail("install-dev.sh", "--scope=" + scope, failure=failure)
        for scope, tool in (("go", "go"), ("node", "npm"), ("python", "python3"), ("rust", "cargo")):
            with self.subTest(scope=scope, missing=tool):
                self.assert_fail("install-dev.sh", "--scope=" + scope, missing=(tool,))
        for scope in ("", "go,,node", "go,invalid", "all,invalid"):
            with self.subTest(scope=scope):
                log = self.assert_fail("install-dev.sh", "--scope=" + scope)
                self.assertEqual(log, "")


    def test_make_callers(self):
        # Exercise the real Make recipes in isolation, replacing only their callees.
        for target in ("install", "install-minimal", "install-standard", "install-full", "install-dev"):
            for status in (0, 7):
                with self.subTest(target=target, callee_status=status):
                    with tempfile.TemporaryDirectory(prefix="pf make contract ") as directory:
                        root = Path(directory)
                        scripts = root / "scripts"
                        scripts.mkdir()
                        shutil.copyfile(SCRIPTS.parent / "Makefile", root / "Makefile")
                        shutil.copyfile(SCRIPTS / "proto.mk", scripts / "proto.mk")
                        for name in ("install.sh", "install-dev.sh"):
                            stub = scripts / name
                            stub.write_text(f"#!/bin/sh\nexit {status}\n")
                            stub.chmod(0o755)
                        env = dict(os.environ)
                        for key in ("MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES"):
                            env.pop(key, None)
                        result = subprocess.run(["make", "-rR", target, "SCOPE=go"],
                                                cwd=root, env=env, text=True,
                                                capture_output=True, timeout=20)
                        output = result.stdout + result.stderr
                        if status == 0:
                            self.assertEqual(result.returncode, 0, output)
                            self.assertIn("PASS: selected", result.stdout)
                        else:
                            self.assertNotEqual(result.returncode, 0, output)
                            self.assertNotIn("PASS: selected", result.stdout)


if __name__ == "__main__":
    unittest.main()
