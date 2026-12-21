# SPDX-License-Identifier: Apache-2.0
"""Disposable unprivileged coordinator entrypoint for the snapshot test."""
from pathlib import Path
import sys

from runtime.mediation.bound_snapshot import run
from runtime.mediation.effect_protocol import decode, MAX_MESSAGE
from runtime.mediation.snapshot_socket import exchange
from runtime.mediation.snapshot_ledger_transport import exchange as ledger_exchange
from runtime.mediation.snapshot_monitor import exchange as monitor_exchange


def main():
    cfg = decode(Path(sys.argv[1]).read_bytes())
    data = decode(sys.stdin.buffer.read(MAX_MESSAGE + 1))
    def transport(grant):
        result = exchange(cfg["socket"], cfg["actuator_uid"], grant)
        if data.get("drop_ack") is True:
            raise OSError("fixture dropped acknowledgment")
        return result
    def ledger_transport(grant, receipt, observation=None):
        ack = ledger_exchange(cfg["ledger_port"], cfg["ledger_ca"], grant, receipt, observation)
        if data.get("drop_ledger_ack") is True:
            raise OSError("fixture dropped ledger acknowledgment")
        if data.get("mutate_ledger_ack") is True:
            ack["payload"]["cost"] += 1
        return ack
    def monitor_transport(envelope, nonce):
        return monitor_exchange(cfg["monitor_socket"], cfg["monitor_uid"], envelope, nonce)
    content = run(Path(cfg["store"]), cfg["authority"], tuple(map(tuple, cfg["allowed"])),
                  tuple((t, s, bytes.fromhex(h)) for t, s, h in cfg["principals"]),
                  Path(cfg["grant_private"]), data["token"], data["request"], transport, policy=cfg["policy"],
                  ledger_transport=ledger_transport if "ledger_port" in cfg else None,
                  monitor_transport=monitor_transport if "monitor_socket" in cfg else None)
    sys.stdout.buffer.write(content)
    return 0


if __name__ == "__main__":
    sys.exit(main())
