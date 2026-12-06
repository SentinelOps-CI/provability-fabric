# SPDX-License-Identifier: Apache-2.0
"""Linux reference transport: mutual kernel UID checks and bounded framing.

One grant per connection. Response consists of one signed receipt frame and
one raw content frame. No caller-selected path or role configuration.
"""
import os
from pathlib import Path
import socket
import sqlite3
import subprocess
import sys
import time

from .bound_snapshot import MAX_CONTENT, actuate, transaction
from .kernel_approval import validate_binding
from .effect_protocol import canonical, decode, MAX_MESSAGE
from .signed_socket import HEADER, PEER, read_exact


def check_peer(sock, expected_uid):
    _, uid, _ = PEER.unpack(sock.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, PEER.size))
    if uid != expected_uid:
        raise PermissionError("unexpected snapshot peer UID")


def read_frame(sock, limit, deadline, *, allow_empty=False):
    size = HEADER.unpack(read_exact(sock, HEADER.size, deadline))[0]
    if size > limit or (size == 0 and not allow_empty):
        raise ValueError("invalid snapshot frame length")
    return read_exact(sock, size, deadline)


def write_frame(sock, raw, limit, *, allow_empty=False):
    if type(raw) is not bytes or len(raw) > limit or (not raw and not allow_empty):
        raise ValueError("invalid snapshot frame length")
    sock.settimeout(5)
    sock.sendall(HEADER.pack(len(raw)) + raw)


def exchange(path, actuator_uid, envelope):
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
        sock.settimeout(5)
        sock.connect(str(path))
        check_peer(sock, actuator_uid)
        write_frame(sock, canonical(envelope), MAX_MESSAGE)
        # Bound the whole response, including actuator execution and signing.
        deadline = time.monotonic() + 45
        receipt = decode(read_frame(sock, MAX_MESSAGE, deadline))
        content = read_frame(sock, MAX_CONTENT, deadline, allow_empty=True)
        return content, receipt


def serve(path, coordinator_uid, store, authority, allowed, receipt_private,
          resources, binary, root, registry_binary, registry_path, policy, monitor_transport=None,
          kernel_approval=None):
    if not authority.get("registry_sha256") or not authority.get("policy_digest"):
        raise ValueError("isolated snapshot requires pinned registry and policy")
    validate_binding(authority, kernel_approval)
    with transaction(store, authority, "actuator"):
        pass
    if os.getuid() == coordinator_uid:
        raise ValueError("distinct snapshot roles required")
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind(str(path))
        os.chmod(path, 0o666)
        listener.listen(8)
        while True:
            peer, _ = listener.accept()
            with peer:
                try:
                    check_peer(peer, coordinator_uid)
                    envelope = decode(read_frame(peer, MAX_MESSAGE, time.monotonic() + 5))
                    content, receipt = actuate(store, authority, allowed, receipt_private,
                                               resources, binary, root, envelope,
                                               registry_binary=registry_binary,
                                               registry_path=registry_path, policy=policy, monitor_transport=monitor_transport,
                                               kernel_approval=kernel_approval)
                    write_frame(peer, canonical(receipt), MAX_MESSAGE)
                    write_frame(peer, content, MAX_CONTENT, allow_empty=True)
                except (OSError, ValueError, TypeError, KeyError, RecursionError,
                        sqlite3.Error, subprocess.SubprocessError):
                    # No content or untrusted diagnostics returned on refusal.
                    continue


def main():
    if len(sys.argv) != 2:
        return 2
    # Configuration is independently provisioned by the trusted operator.
    cfg = decode(Path(sys.argv[1]).read_bytes())
    monitor_transport = None
    if "monitor_socket" in cfg:
        from .snapshot_monitor import exchange as monitor_exchange
        monitor_transport = lambda envelope, nonce: monitor_exchange(
            cfg["monitor_socket"], cfg["monitor_uid"], envelope, nonce)
    serve(Path(cfg["socket"]), cfg["coordinator_uid"], Path(cfg["store"]),
          cfg["authority"], tuple(map(tuple, cfg["allowed"])), Path(cfg["receipt_private"]),
          cfg["resources"], Path(cfg["binary"]), Path(cfg["root"]),
          Path(cfg["registry_binary"]), Path(cfg["registry_path"]), cfg["policy"], monitor_transport,
          cfg.get("kernel_approval"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
