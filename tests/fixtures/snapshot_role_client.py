# SPDX-License-Identifier: Apache-2.0
"""Disposable unprivileged coordinator entrypoint for the snapshot test."""
from pathlib import Path
import sys

from runtime.mediation.bound_snapshot import run
from runtime.mediation.effect_protocol import decode, MAX_MESSAGE
from runtime.mediation.snapshot_socket import exchange


def main():
    cfg = decode(Path(sys.argv[1]).read_bytes())
    data = decode(sys.stdin.buffer.read(MAX_MESSAGE + 1))
    def transport(grant):
        result = exchange(cfg["socket"], cfg["actuator_uid"], grant)
        if data.get("drop_ack") is True:
            raise OSError("fixture dropped acknowledgment")
        return result
    content = run(Path(cfg["store"]), cfg["authority"], tuple(map(tuple, cfg["allowed"])),
                  tuple((t, s, bytes.fromhex(h)) for t, s, h in cfg["principals"]),
                  Path(cfg["grant_private"]), data["token"], data["request"], transport, policy=cfg["policy"])
    sys.stdout.buffer.write(content)
    return 0


if __name__ == "__main__":
    sys.exit(main())
