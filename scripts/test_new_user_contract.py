"""Exercise the smoke script's exit contract with synthetic CLI/tool fixtures.
These tests do not validate the real pf binary or Lean/Rust functionality.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name('test-new-user.sh')
REQUIRED = ('spec.yaml', 'spec.md', 'proofs/Spec.lean', 'proofs/lakefile.lean')
STUB = '''#!/bin/bash
set -eu
case "$1" in
  --help) [[ "$FAIL_AT" != help ]] ;;
  init)
    [[ "$FAIL_AT" != init ]] || exit 7
    mkdir -p "bundles/$2"
    cp -R spec-templates/v1/. "bundles/$2/"
    [[ "$FAIL_AT" != file ]] || rm "bundles/$2/spec.md"
    ;;
  bundle)
    [[ "$FAIL_AT" != pack ]] || exit 8
    case "$FAIL_AT" in
      absent) exit 0 ;;
      corrupt) printf bad > "$5" ;;
      member) rm "$3/spec.md"; tar -czf "$5" -C "$3" spec.yaml proofs ;;
      *) tar -czf "$5" -C "$3" spec.yaml spec.md proofs ;;
    esac
    ;;
  *) exit 99 ;;
esac
'''

class SmokeContract(unittest.TestCase):
    def run_case(self, failure='', mode='--minimal'):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            script = root / 'scripts/test-new-user.sh'
            script.parent.mkdir()
            shutil.copyfile(SCRIPT, script)
            template = root / 'spec-templates/v1'
            for name in REQUIRED:
                path = template / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('fixture\n')
            binary = root / 'core/cli/pf/pf'
            binary.parent.mkdir(parents=True)
            if failure != 'cli':
                binary.write_text(STUB)
                binary.chmod(0o755)
            user_bundle = root / 'bundles/test-new-user-agent'
            user_bundle.mkdir(parents=True)
            sentinel = user_bundle / 'user.txt'
            sentinel.write_text('preserve me')
            scratch = root / 'scratch'
            scratch.mkdir()
            tools = root / 'tools'
            tools.mkdir()
            for name in ('bash', 'mkdir', 'mktemp', 'cp', 'rm', 'tar', 'grep', 'dirname', 'gzip'):
                source = shutil.which(name)
                self.assertIsNotNone(source, name)
                (tools / name).symlink_to(source)
            for name in ('lake', 'cargo'):
                tool = tools / name
                cwd_check = '[[ "$PWD" == "$FIXTURE_ROOT/spec-templates/v1/proofs" ]] || exit 90\n' if name == 'lake' else ''
                tool.write_text(f'#!/bin/bash\n{cwd_check}[[ "$FAIL_AT" != {name} ]]\n')
                tool.chmod(0o755)
            env = dict(os.environ, FAIL_AT=failure, FIXTURE_ROOT=str(root), TMPDIR=str(scratch), PATH=str(tools), TEST_MODE='minimal')
            result = subprocess.run(['bash', str(script), mode], cwd=root, env=env, text=True, capture_output=True, timeout=20)
            self.assertEqual(sentinel.read_text(), 'preserve me')
            self.assertEqual(list(scratch.iterdir()), [])
            return result

    def test_success(self):
        for mode in ('--minimal', '--standard', '--full'):
            with self.subTest(mode=mode):
                result = self.run_case(mode=mode)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn('PASS: required first-run smoke checks', result.stdout)

    def test_failures(self):
        for case in ('cli', 'help', 'init', 'file', 'pack', 'absent', 'corrupt', 'member', 'lake', 'cargo'):
            with self.subTest(case=case):
                result = self.run_case(case, '--standard' if case in ('lake', 'cargo') else '--minimal')
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn('PASS: required first-run smoke checks', result.stdout)

    def test_invalid_mode(self):
        result = self.run_case(mode='--unknown')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('unknown argument', result.stderr)

if __name__ == '__main__':
    unittest.main()
