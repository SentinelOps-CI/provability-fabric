#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise the actual SDK npm watch command in a disposable source archive."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

PASSED = "[sdk-test] tests passed"
FAILED = "[sdk-test] tests failed"
COMPILE_FAILED = "[sdk-test] compile failed"


def main():
    sdk = Path(sys.argv[1]).resolve()
    evidence = Path(sys.argv[2]).resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    assert sdk.name == "typescript" and not (sdk / ".git").exists()
    source = sdk / "src" / "__tests__" / "smoke.test.ts"
    probe = source.with_name("watch-probe.test.ts")
    assert not probe.exists()
    original = source.read_bytes()
    log = evidence / "sdk-watch.log"

    def wait_for(marker, start, *, count=None, timeout=90):
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            current = log.read_text(encoding="utf-8", errors="replace")
            segment = current[start:]
            if marker in segment:
                if count is not None:
                    assert f"# tests {count}\n" in segment, segment
                return len(current)
            if proc.poll() is not None:
                raise AssertionError(f"watch exited {proc.returncode}: {segment}")
            time.sleep(0.1)
        raise AssertionError(f"timeout waiting for {marker}: {segment}")

    def probe_code(expected):
        return (
            "import assert from 'node:assert/strict';\n"
            "import { test } from 'node:test';\n"
            f"test('watch probe', () => assert.equal(1, {expected}));\n"
        )

    with log.open("w", encoding="utf-8") as stream:
        proc = subprocess.Popen(
            ["npm", "run", "test:watch"], cwd=sdk, stdout=stream,
            stderr=subprocess.STDOUT, start_new_session=True,
        )
        try:
            cursor = wait_for(PASSED, 0, count=14)
            source.write_bytes(original + b"\nconst watchCompileProbe: number = 'invalid';\n")
            cursor = wait_for(COMPILE_FAILED, cursor)
            time.sleep(1)
            tail = log.read_text(encoding="utf-8", errors="replace")[cursor:]
            assert PASSED not in tail and FAILED not in tail and "# tests " not in tail, tail
            cursor += len(tail)
            source.write_bytes(original)
            cursor = wait_for(PASSED, cursor, count=14)
            probe.write_text(probe_code(2), encoding="utf-8")
            cursor = wait_for(FAILED, cursor, count=15)
            probe.write_text(probe_code(1), encoding="utf-8")
            cursor = wait_for(PASSED, cursor, count=15)
            probe.unlink()
            cursor = wait_for(PASSED, cursor, count=14)
            # At idle, the wrapper and npm shell share the process group.
            os.killpg(proc.pid, signal.SIGTERM)
            proc.wait(timeout=15)
            assert proc.returncode in (-signal.SIGTERM, 128 + signal.SIGTERM), proc.returncode
        finally:
            source.write_bytes(original)
            probe.unlink(missing_ok=True)
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=15)
    # npm may return immediately after its shell is signalled; allow the
    # runner's own cleanup to finish before checking the build directories.
    deadline = time.monotonic() + 10
    while list(sdk.glob(".test-dist-*")) and time.monotonic() < deadline:
        time.sleep(0.1)
    assert not list(sdk.glob(".test-dist-*")), "watch left generated test output"
    assert source.read_bytes() == original and not probe.exists()
    print("Watch qualification: baseline, compiler failure/no stale tests, recovery, "
          "new failing test, repair, deletion, shutdown; all checks passed.")


if __name__ == "__main__":
    main()
