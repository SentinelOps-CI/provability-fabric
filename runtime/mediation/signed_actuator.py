# SPDX-License-Identifier: Apache-2.0
"""Subprocess actuator entrypoint; no coordinator private key in its inputs."""
import os
from pathlib import Path
import sqlite3
import subprocess
import sys

from .effect_protocol import canonical,decode,MAX_MESSAGE
from .signed_engine import actuate


def main():
    if len(sys.argv)!=2:
        return 2
    try:
        response=actuate(Path(sys.argv[1]),os.environ["PF_REFERENCE_DEPLOYMENT"],
            bytes.fromhex(os.environ["PF_REFERENCE_GRANT_PUBLIC"]),
            Path(os.environ["PF_REFERENCE_RECEIPT_PRIVATE"]),
            decode(sys.stdin.buffer.read(MAX_MESSAGE+1)))
        sys.stdout.buffer.write(canonical(response)+b"\n")
        return 0
    except (OSError,ValueError,KeyError,TypeError,sqlite3.Error,subprocess.SubprocessError):
        print("signed actuator request failed",file=sys.stderr)
        return 1


if __name__=="__main__":
    sys.exit(main())
