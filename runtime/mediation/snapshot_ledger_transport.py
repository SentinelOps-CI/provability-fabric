# SPDX-License-Identifier: Apache-2.0
"""Bounded, server-authenticated TLS/TCP transport for the disposable ledger."""
import socket
import ssl
import time

from .effect_protocol import canonical, decode, MAX_MESSAGE
from .snapshot_socket import read_frame, write_frame


def exchange(port, ca_file, grant, receipt, observation=None):
    if type(port) is not int or not 1 <= port <= 65535:
        raise ValueError("invalid ledger port")
    context = ssl.create_default_context(cafile=str(ca_file))
    context.minimum_version = ssl.TLSVersion.TLSv1_2
    with socket.create_connection(("127.0.0.1", port), timeout=5) as raw:
        with context.wrap_socket(raw, server_hostname="127.0.0.1") as peer:
            pair = {"grant": grant, "receipt": receipt}
            if observation is not None:
                pair["coordinator_observation"] = observation
            write_frame(peer, canonical(pair), MAX_MESSAGE)
            return decode(read_frame(peer, MAX_MESSAGE, time.monotonic() + 30))
