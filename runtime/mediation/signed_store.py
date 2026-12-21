# SPDX-License-Identifier: Apache-2.0
"""Durable, explicitly provisioned reference stores; never recreate on recovery."""
import sqlite3
from pathlib import Path

from .effect_protocol import canonical, decode

CONTROL = """
CREATE TABLE limits(tenant TEXT PRIMARY KEY,budget INTEGER NOT NULL,spam INTEGER NOT NULL,assumption TEXT NOT NULL);
CREATE TABLE operations(tenant TEXT NOT NULL,operation TEXT NOT NULL,
    grant BLOB NOT NULL,amount INTEGER NOT NULL,
    status TEXT NOT NULL CHECK(status IN ('pending','committed','denied')),
    reason TEXT NOT NULL,receipt BLOB,
    PRIMARY KEY(tenant,operation),
    CHECK((status='committed' AND receipt IS NOT NULL) OR (status!='committed' AND receipt IS NULL)));
"""
EFFECT = """
CREATE TABLE effects(tenant TEXT NOT NULL,operation TEXT NOT NULL,
    grant BLOB NOT NULL,amount INTEGER NOT NULL CHECK(amount>0),
    PRIMARY KEY(tenant,operation));
"""


def connect(path, identity, role):
    # mode=rw: loss of a durable store must never silently reset idempotency.
    db = sqlite3.connect(Path(path).resolve().as_uri()+"?mode=rw",uri=True,timeout=10,isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        row=db.execute("SELECT role,binding FROM identity WHERE singleton=1").fetchone()
        if row != (role,canonical(identity)):
            raise ValueError("durable store binding mismatch")
        return db
    except BaseException:
        db.close()
        raise


def provision(path, identity, role, limits=()):
    # Creation is a distinct trusted operator action. Never overwrite.
    path=Path(path)
    with path.open("xb"):
        pass
    db=sqlite3.connect(path,isolation_level=None)
    try:
        db.execute("PRAGMA synchronous=FULL")
        schema=CONTROL if role=="coordinator" else EFFECT if role=="actuator" else None
        if schema is None:
            raise ValueError("unknown store role")
        db.executescript("BEGIN IMMEDIATE; CREATE TABLE identity(singleton INTEGER PRIMARY KEY CHECK(singleton=1),role TEXT NOT NULL,binding BLOB NOT NULL);"+schema)
        db.execute("INSERT INTO identity VALUES(1,?,?)",(role,canonical(identity)))
        if role=="coordinator":
            from .effect_protocol import valid_request
            for tenant,budget,spam,assumption in limits:
                if (type(budget) is not int or not 0<=budget<=10**12
                    or not valid_request(dict(tenant=tenant,subject="fixture",operation="fixture",
                                              amount=1,spam_ppm=spam,assumption=assumption))):
                    raise ValueError("invalid limit")
                db.execute("INSERT INTO limits VALUES(?,?,?,?)",(tenant,budget,spam,assumption))
        db.commit()
    finally:
        db.close()
