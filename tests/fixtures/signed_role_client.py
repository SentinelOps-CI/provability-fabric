# SPDX-License-Identifier: Apache-2.0
"""Unprivileged coordinator fixture. Caller supplies only a typed request."""
import hashlib
import os
from pathlib import Path
import sys

from runtime.mediation.effect_protocol import canonical,decode,MAX_MESSAGE
from runtime.mediation.signed_engine import SignedCoordinator
from runtime.mediation.signed_socket import exchange


def main():
    data=decode(sys.stdin.buffer.read(MAX_MESSAGE+1))
    token=data["token"]
    coordinator=SignedCoordinator(Path(os.environ["PF_REFERENCE_CONTROL"]),"isolation-fixture",
        (("tenant","subject",bytes.fromhex(os.environ["PF_REFERENCE_TOKEN_DIGEST"])),),
        Path(os.environ["PF_REFERENCE_GRANT_PRIVATE"]),
        bytes.fromhex(os.environ["PF_REFERENCE_RECEIPT_PUBLIC"]))
    def transport(grant):
        receipt=exchange(os.environ["PF_REFERENCE_SOCKET"],grant)
        if data.get("drop_ack") is True:
            raise OSError("fixture dropped acknowledgment")
        return receipt
    result=coordinator.run(token,data["request"],transport)
    sys.stdout.buffer.write(canonical(list(result))+b"\n")
    return 0


if __name__=="__main__":
    sys.exit(main())
