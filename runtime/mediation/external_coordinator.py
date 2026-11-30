# SPDX-License-Identifier: Apache-2.0
"""Reference coordinator: durable reservation followed by recoverable dispatch.

Pending reservations are intentionally never released merely because a
transport fails. This trades availability for safety in ambiguous cases.
"""
import hashlib
import hmac
import sqlite3
import subprocess

from .effect_protocol import digest, open_seal, seal, valid_request


class Coordinator:
    def __init__(self, path, principals, limits, grant_key, receipt_key):
        if (not isinstance(grant_key, bytes) or not isinstance(receipt_key, bytes)
                or len(grant_key) != 32 or len(receipt_key) != 32 or grant_key == receipt_key):
            raise ValueError("distinct provisioned keys required")
        self.path = path
        self.principals = tuple(principals)
        if not 1 <= len(self.principals) <= 128:
            raise ValueError("bounded principal mapping required")
        for principal in self.principals:
            if (not isinstance(principal, tuple) or len(principal) != 3
                    or not isinstance(principal[2], bytes) or len(principal[2]) != 32
                    or not valid_request(dict(tenant=principal[0],subject=principal[1],
                                              operation="fixture",amount=1,spam_ppm=0,
                                              assumption="fixture"))):
                raise ValueError("invalid provisioned principal")
        if len({p[2] for p in self.principals}) != len(self.principals):
            raise ValueError("ambiguous principal mapping")
        self.grant_key = grant_key
        self.receipt_key = receipt_key
        db = self.connect()
        try:
            db.executescript("""
              CREATE TABLE IF NOT EXISTS limits (
                tenant TEXT PRIMARY KEY, budget INTEGER NOT NULL,
                spam INTEGER NOT NULL, assumption TEXT NOT NULL);
              CREATE TABLE IF NOT EXISTS operations (
                tenant TEXT NOT NULL, operation TEXT NOT NULL,
                digest TEXT NOT NULL, amount INTEGER NOT NULL,
                status TEXT NOT NULL CHECK(status IN ('pending','committed','denied')),
                reason TEXT NOT NULL, PRIMARY KEY(tenant,operation));
            """)
            db.execute("BEGIN IMMEDIATE")
            for tenant, budget, spam, assumption in limits:
                if (type(budget) is not int or not 0 <= budget <= 10**12
                    or not valid_request(dict(tenant=tenant,subject="fixture",operation="fixture",
                                              amount=1,spam_ppm=spam,assumption=assumption))):
                    raise ValueError("invalid provisioned limit")
                db.execute("INSERT OR IGNORE INTO limits VALUES(?,?,?,?)",
                           (tenant,budget,spam,assumption))
                if db.execute("SELECT budget,spam,assumption FROM limits WHERE tenant=?",
                              (tenant,)).fetchone() != (budget,spam,assumption):
                    raise ValueError("configuration differs from durable account")
            db.commit()
        finally:
            db.close()

    def connect(self):
        db = sqlite3.connect(self.path, timeout=10, isolation_level=None)
        db.execute("PRAGMA synchronous=FULL")
        return db

    def reserve(self, token, obj):
        if not valid_request(obj) or not isinstance(token,str) or not 32 <= len(token) <= 256 or not token.isascii():
            return "denied", "invalid_request"
        supplied = hashlib.sha256(token.encode("ascii")).digest()
        principal = None
        for tenant, subject, token_hash in self.principals:
            if hmac.compare_digest(token_hash,supplied):
                principal = (tenant,subject)
        if principal != (obj["tenant"],obj["subject"]):
            return "denied", "unauthorized"
        key = (obj["tenant"],obj["operation"])
        identity = digest(obj)
        db = self.connect()
        try:
            db.execute("BEGIN IMMEDIATE")
            old = db.execute("SELECT digest,status,reason FROM operations WHERE tenant=? AND operation=?",key).fetchone()
            if old is not None:
                db.commit()
                return old[1:] if old[0] == identity else ("denied","operation_conflict")
            limits = db.execute("SELECT budget,spam,assumption FROM limits WHERE tenant=?",(key[0],)).fetchone()
            if limits is None:
                db.rollback()
                return "denied","unknown_account"
            budget,spam,assumption = limits
            used = db.execute("SELECT COALESCE(SUM(amount),0) FROM operations WHERE tenant=? AND status IN ('pending','committed')",(key[0],)).fetchone()[0]
            reason = ("assumption_drift" if obj["assumption"] != assumption else
                      "spam_limit" if obj["spam_ppm"] > spam else
                      "budget_limit" if obj["amount"] > budget-used else "reserved")
            status = "pending" if reason == "reserved" else "denied"
            db.execute("INSERT INTO operations VALUES(?,?,?,?,?,?)",(*key,identity,obj["amount"],status,reason))
            db.commit()
            return status,reason
        finally:
            db.close()

    def run(self, token, obj, transport):
        # Freeze the scalar request before reserving or calling untrusted transport.
        if not isinstance(obj, dict):
            return "denied","invalid_request"
        obj = dict(obj)
        status,reason = self.reserve(token,obj)
        if status != "pending":
            return status,reason
        identity = digest(obj)
        grant = seal(self.grant_key,b"pf-local-grant-v1",obj)
        try:
            receipt = open_seal(self.receipt_key,b"pf-local-receipt-v1",transport(grant))
            if receipt != {"request_digest":identity,"status":"committed"}:
                raise ValueError("receipt mismatch")
        except (OSError, ValueError, TypeError, subprocess.SubprocessError):
            # Reconcile only by retrying the same authenticated operation.
            # A lost acknowledgment is not a denial or a committed result.
            return "pending","outcome_unconfirmed"
        db = self.connect()
        try:
            db.execute("BEGIN IMMEDIATE")
            changed = db.execute("""UPDATE operations SET status='committed',reason='committed'
                WHERE tenant=? AND operation=? AND digest=? AND status='pending'""",
                (obj["tenant"],obj["operation"],identity)).rowcount
            if changed != 1 and db.execute("SELECT status,digest FROM operations WHERE tenant=? AND operation=?",
                (obj["tenant"],obj["operation"])).fetchone() != ("committed",identity):
                raise RuntimeError("durable reservation disappeared")
            db.commit()
            return "committed","committed"
        finally:
            db.close()
