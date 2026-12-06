# SPDX-License-Identifier: Apache-2.0
"""Reference mediator for one real, bounded local effect: a debit.

This is an executable specification, not a production service or a general
tool broker. The SQLite database is the effect store AND decision journal.
There is no claim of atomicity with external tools or remote ledgers.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import hmac
import json
from pathlib import Path
import re
import sqlite3

IDENT = re.compile(r"[A-Za-z0-9_-]{1,128}\Z")
MAX_AMOUNT = 10**12
SCHEMA = """
CREATE TABLE IF NOT EXISTS account (
 tenant TEXT PRIMARY KEY, budget INTEGER NOT NULL CHECK(budget >= 0),
 spent INTEGER NOT NULL CHECK(spent >= 0 AND spent <= budget),
 spam_limit INTEGER NOT NULL CHECK(spam_limit BETWEEN 0 AND 1000000),
 assumption TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS journal (
 tenant TEXT NOT NULL REFERENCES account(tenant), operation TEXT NOT NULL,
 subject TEXT NOT NULL, request_digest TEXT NOT NULL,
 verdict TEXT NOT NULL CHECK(verdict IN ('allow','deny')),
 reason TEXT NOT NULL, amount INTEGER NOT NULL,
 PRIMARY KEY(tenant,operation)
);
CREATE TABLE IF NOT EXISTS effect (
 tenant TEXT NOT NULL, operation TEXT NOT NULL,
 amount INTEGER NOT NULL CHECK(amount > 0),
 PRIMARY KEY(tenant,operation),
 FOREIGN KEY(tenant,operation) REFERENCES journal(tenant,operation)
);
"""


@dataclass(frozen=True)
class Principal:
    tenant: str
    subject: str
    token_digest: bytes


@dataclass(frozen=True)
class Debit:
    operation: str
    amount: int
    spam_ppm: int
    assumption: str


@dataclass(frozen=True)
class Decision:
    verdict: str
    reason: str
    replay: bool = False


def identifier(value: str) -> bool:
    return isinstance(value, str) and IDENT.fullmatch(value) is not None


def connect(path: Path) -> sqlite3.Connection:
    db = sqlite3.connect(path, timeout=10, isolation_level=None)
    db.execute("PRAGMA foreign_keys=ON")
    db.execute("PRAGMA synchronous=FULL")
    return db


def provision(path: Path, tenant: str, budget: int, spam_limit: int, assumption: str) -> None:
    """Trusted offline provisioning; existing accounts cannot be overwritten."""
    if (not identifier(tenant) or type(budget) is not int or not 0 <= budget <= MAX_AMOUNT
            or type(spam_limit) is not int or not 0 <= spam_limit <= 1000000
            or not identifier(assumption)):
        raise ValueError("invalid account configuration")
    db = connect(path)
    try:
        db.executescript(SCHEMA)
        db.execute("INSERT INTO account VALUES(?,?,0,?,?)", (tenant,budget,spam_limit,assumption))
    finally:
        db.close()


class Mediator:
    def __init__(self, path: Path, principals: tuple[Principal, ...]):
        if not principals or len(principals) > 128:
            raise ValueError("bounded provisioned principal set required")
        if any(not identifier(p.tenant) or not identifier(p.subject)
               or not isinstance(p.token_digest, bytes) or len(p.token_digest) != 32
               for p in principals):
            raise ValueError("invalid principal configuration")
        if len({p.token_digest for p in principals}) != len(principals):
            raise ValueError("ambiguous token binding")
        self._path = path
        self._principals = principals

    def authenticate(self, token: str) -> Principal | None:
        if not isinstance(token, str) or not 32 <= len(token) <= 256 or not token.isascii():
            return None
        digest = hashlib.sha256(token.encode("ascii")).digest()
        matched = None
        for principal in self._principals:
            if hmac.compare_digest(digest, principal.token_digest):
                matched = principal
        return matched

    def debit(self, token: str, tenant: str, request: Debit) -> Decision:
        principal = self.authenticate(token)
        if principal is None or principal.tenant != tenant:
            return Decision("deny", "unauthorized")
        if (not isinstance(request, Debit) or not identifier(request.operation)
                or type(request.amount) is not int or not 1 <= request.amount <= MAX_AMOUNT
                or type(request.spam_ppm) is not int or not 0 <= request.spam_ppm <= 1000000
                or not identifier(request.assumption)):
            return Decision("deny", "invalid_request")
        # The digest includes authenticated authority and every effect input.
        encoded = json.dumps([tenant,principal.subject,request.operation,request.amount,
                              request.spam_ppm,request.assumption], separators=(",",":"),
                             ensure_ascii=True).encode("ascii")
        digest = hashlib.sha256(encoded).hexdigest()
        db = connect(self._path)
        try:
            # Serialize check and commitment across distinct connections.
            db.execute("BEGIN IMMEDIATE")
            previous = db.execute(
                "SELECT subject,request_digest,verdict,reason FROM journal WHERE tenant=? AND operation=?",
                (tenant,request.operation)).fetchone()
            if previous is not None:
                db.commit()
                if previous[:2] != (principal.subject,digest):
                    return Decision("deny", "operation_conflict")
                return Decision(previous[2],previous[3],True)
            account = db.execute("SELECT budget,spent,spam_limit,assumption FROM account WHERE tenant=?",
                                 (tenant,)).fetchone()
            if account is None:
                db.rollback()
                return Decision("deny","unknown_account")
            budget,spent,spam_limit,assumption = account
            if request.assumption != assumption:
                verdict,reason = "deny","assumption_drift"
            elif request.spam_ppm > spam_limit:
                verdict,reason = "deny","spam_limit"
            elif request.amount > budget-spent:
                verdict,reason = "deny","budget_limit"
            else:
                verdict,reason = "allow","committed"
            db.execute("INSERT INTO journal VALUES(?,?,?,?,?,?,?)",
                       (tenant,request.operation,principal.subject,digest,verdict,reason,request.amount))
            if verdict == "allow":
                db.execute("UPDATE account SET spent=spent+? WHERE tenant=?",(request.amount,tenant))
                db.execute("INSERT INTO effect VALUES(?,?,?)",(tenant,request.operation,request.amount))
            # No successful verdict leaves this boundary before commit.
            db.commit()
            return Decision(verdict,reason)
        except BaseException:
            if db.in_transaction:
                db.rollback()
            raise
        finally:
            db.close()
