# SPDX-License-Identifier: Apache-2.0
"""Linux-only, local reference transport with kernel peer-UID authentication."""
import os
from pathlib import Path
import socket
import sqlite3
import struct
import subprocess
import sys
import time

from .effect_protocol import canonical, decode, MAX_MESSAGE
from .signed_engine import actuate

HEADER = struct.Struct("!I")
PEER = struct.Struct("3i")


def read_exact(sock, count, deadline):
    data=bytearray()
    while len(data)<count:
        remaining=deadline-time.monotonic()
        if remaining<=0:
            raise TimeoutError("frame deadline")
        sock.settimeout(remaining)
        part=sock.recv(count-len(data))
        if not part:
            raise ValueError("incomplete frame")
        data.extend(part)
    return bytes(data)


def receive(sock):
    deadline=time.monotonic()+5
    size=HEADER.unpack(read_exact(sock,HEADER.size,deadline))[0]
    if not 1<=size<=MAX_MESSAGE:
        raise ValueError("invalid frame size")
    return decode(read_exact(sock,size,deadline))


def send(sock,obj):
    raw=canonical(obj)
    if not 1<=len(raw)<=MAX_MESSAGE:
        raise ValueError("invalid frame size")
    sock.settimeout(5)
    sock.sendall(HEADER.pack(len(raw))+raw)


def exchange(path,envelope):
    with socket.socket(socket.AF_UNIX,socket.SOCK_STREAM) as sock:
        sock.settimeout(5)
        sock.connect(str(path))
        send(sock,envelope)
        return receive(sock)


def serve(path,allowed_uid,store,deployment,grant_public,receipt_private):
    # A privileged operator provisions the parent directory; never unlink
    # an arbitrary existing socket or accept a caller-controlled DB path.
    with socket.socket(socket.AF_UNIX,socket.SOCK_STREAM) as listener:
        listener.bind(str(path))
        os.chmod(path,0o666)
        listener.listen(8)
        while True:
            peer,_=listener.accept()
            with peer:
                try:
                    _,uid,_=PEER.unpack(peer.getsockopt(socket.SOL_SOCKET,socket.SO_PEERCRED,PEER.size))
                    if uid!=allowed_uid:
                        continue
                    envelope=receive(peer)
                    response=actuate(store,deployment,grant_public,receipt_private,envelope)
                    send(peer,response)
                except (OSError,ValueError,TypeError,KeyError,RecursionError,
                        sqlite3.Error,subprocess.SubprocessError):
                    # An unconfirmed operation remains pending at coordinator.
                    continue


def main():
    if len(sys.argv)!=3:
        return 2
    serve(Path(sys.argv[1]),int(os.environ["PF_REFERENCE_COORDINATOR_UID"]),Path(sys.argv[2]),
          os.environ["PF_REFERENCE_DEPLOYMENT"],bytes.fromhex(os.environ["PF_REFERENCE_GRANT_PUBLIC"]),
          Path(os.environ["PF_REFERENCE_RECEIPT_PRIVATE"]))
    return 0


if __name__=="__main__":
    sys.exit(main())
