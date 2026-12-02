# SPDX-License-Identifier: Apache-2.0
"""Separate-process reference actuator with a durable idempotency table.

One concrete effect: append an immutable debit entry in a separate database.
No shell, network, or arbitrary tool adapter is exposed.
"""
import os
from pathlib import Path
import sqlite3
import sys

from .effect_protocol import MAX_MESSAGE, canonical, decode, digest, open_seal, seal, valid_request


def execute(path, request, grant_key, receipt_key):
    obj = open_seal(grant_key, b"pf-local-grant-v1", request)
    if not valid_request(obj):
        raise ValueError("invalid grant")
    identity = digest(obj)
    db = sqlite3.connect(path, timeout=10, isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        db.execute("""CREATE TABLE IF NOT EXISTS effects (
            tenant TEXT, operation TEXT, subject TEXT, amount INTEGER CHECK(amount>0),
            request_digest TEXT NOT NULL, PRIMARY KEY(tenant,operation))""")
        db.execute("BEGIN IMMEDIATE")
        old = db.execute("SELECT request_digest FROM effects WHERE tenant=? AND operation=?",
                         (obj["tenant"], obj["operation"])).fetchone()
        if old is None:
            db.execute("INSERT INTO effects VALUES(?,?,?,?,?)",
                       (obj["tenant"], obj["operation"], obj["subject"], obj["amount"], identity))
        elif old[0] != identity:
            db.rollback()
            raise ValueError("conflicting operation")
        db.commit()
        return seal(receipt_key, b"pf-local-receipt-v1",
                    {"request_digest": identity, "status": "committed"})
    finally:
        db.close()


def main():
    if len(sys.argv) != 2:
        return 2
    try:
        grant_key = bytes.fromhex(os.environ["PF_REFERENCE_GRANT_KEY"])
        receipt_key = bytes.fromhex(os.environ["PF_REFERENCE_RECEIPT_KEY"])
        if len(grant_key) != 32 or len(receipt_key) != 32 or grant_key == receipt_key:
            raise ValueError("distinct provisioned keys required")
        result = execute(Path(sys.argv[1]), decode(sys.stdin.buffer.read(MAX_MESSAGE+1)),
                         grant_key, receipt_key)
        sys.stdout.buffer.write(canonical(result) + b"\n")
        return 0
    except (ValueError, KeyError, TypeError, OSError, sqlite3.Error):
        print("actuator request failed", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
