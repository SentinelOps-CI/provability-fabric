# SPDX-License-Identifier: Apache-2.0
"""Reference role implementations. The coordinator has no receipt signing key."""
import hashlib
import hmac
import sqlite3
import subprocess

from .effect_protocol import canonical, decode, valid_request
from .signed_protocol import binding, grant_payload, receipt_payload, sign, verify, public_key, GRANT, RECEIPT
from .signed_store import connect


class SignedCoordinator:
    def __init__(self,path,deployment,principals,grant_private,receipt_public):
        self.identity=binding(deployment,public_key(grant_private),receipt_public)
        self.path=path
        self.grant_private=grant_private
        self.receipt_public=receipt_public
        self.principals=tuple(principals)
        if not 1<=len(self.principals)<=128:
            raise ValueError("bounded principal set required")
        for p in self.principals:
            if (not isinstance(p,tuple) or len(p)!=3 or not isinstance(p[2],bytes) or len(p[2])!=32
                or not valid_request(dict(tenant=p[0],subject=p[1],operation="fixture",amount=1,spam_ppm=0,assumption="fixture"))):
                raise ValueError("invalid principal")
        if len({p[2] for p in self.principals})!=len(self.principals):
            raise ValueError("ambiguous principal")
        db=connect(self.path,self.identity,"coordinator")
        db.close()

    def reserve(self,token,request):
        if not valid_request(request) or not isinstance(token,str) or not 32<=len(token)<=256 or not token.isascii():
            return "denied","invalid_request"
        token_digest=hashlib.sha256(token.encode("ascii")).digest()
        principal=None
        for tenant,subject,expected in self.principals:
            if hmac.compare_digest(expected,token_digest):
                principal=tenant,subject
        if principal!=(request["tenant"],request["subject"]):
            return "denied","unauthorized"
        grant=canonical(grant_payload(self.identity,request))
        key=request["tenant"],request["operation"]
        db=connect(self.path,self.identity,"coordinator")
        try:
            db.execute("BEGIN IMMEDIATE")
            previous=db.execute("SELECT grant,status,reason FROM operations WHERE tenant=? AND operation=?",key).fetchone()
            if previous is not None:
                db.commit()
                return previous[1:] if previous[0]==grant else ("denied","operation_conflict")
            limits=db.execute("SELECT budget,spam,assumption FROM limits WHERE tenant=?",(key[0],)).fetchone()
            if limits is None:
                db.rollback()
                return "denied","unknown_account"
            budget,spam,assumption=limits
            used=db.execute("SELECT COALESCE(SUM(amount),0) FROM operations WHERE tenant=? AND status IN ('pending','committed')",(key[0],)).fetchone()[0]
            reason=("assumption_drift" if request["assumption"]!=assumption else
                    "spam_limit" if request["spam_ppm"]>spam else
                    "budget_limit" if request["amount"]>budget-used else "reserved")
            status="pending" if reason=="reserved" else "denied"
            db.execute("INSERT INTO operations VALUES(?,?,?,?,?,?,NULL)",(*key,grant,request["amount"],status,reason))
            db.commit()
            return status,reason
        finally:
            db.close()

    def run(self,token,request,transport):
        if not isinstance(request,dict):
            return "denied","invalid_request"
        request=dict(request)
        status,reason=self.reserve(token,request)
        if status=="denied":
            return status,reason
        grant=grant_payload(self.identity,request)
        key=request["tenant"],request["operation"]
        if status=="committed":
            db=connect(self.path,self.identity,"coordinator")
            try:
                row=db.execute("SELECT receipt FROM operations WHERE tenant=? AND operation=?",key).fetchone()
                if row is None or verify(self.receipt_public,RECEIPT,decode(row[0]))!=receipt_payload(grant):
                    raise ValueError("invalid durable acknowledgment")
                return "committed","committed"
            finally:
                db.close()
        try:
            if public_key(self.grant_private).hex()!=self.identity["grant_public"]:
                raise ValueError("grant signer changed")
            envelope=transport(sign(self.grant_private,GRANT,grant))
            if verify(self.receipt_public,RECEIPT,envelope)!=receipt_payload(grant):
                raise ValueError("wrong effect acknowledgment")
            receipt=canonical(envelope)
        except (OSError,ValueError,TypeError,subprocess.SubprocessError):
            return "pending","outcome_unconfirmed"
        db=connect(self.path,self.identity,"coordinator")
        try:
            db.execute("BEGIN IMMEDIATE")
            changed=db.execute("UPDATE operations SET status='committed',reason='committed',receipt=? WHERE tenant=? AND operation=? AND grant=? AND status='pending'",
                               (receipt,*key,canonical(grant))).rowcount
            if changed!=1:
                row=db.execute("SELECT grant,status,receipt FROM operations WHERE tenant=? AND operation=?",key).fetchone()
                if (row is None or row[:2]!=(canonical(grant),"committed")
                    or verify(self.receipt_public,RECEIPT,decode(row[2]))!=receipt_payload(grant)):
                    raise RuntimeError("inconsistent committed reservation")
            db.commit()
            return "committed","committed"
        finally:
            db.close()


def actuate(path,deployment,grant_public,receipt_private,envelope):
    identity=binding(deployment,grant_public,public_key(receipt_private))
    grant=verify(grant_public,GRANT,envelope)
    if not isinstance(grant,dict) or set(grant)!={"authority","request"}:
        raise ValueError("invalid grant fields")
    request=grant["request"]
    if grant!=grant_payload(identity,request):
        raise ValueError("grant authority mismatch")
    key=request["tenant"],request["operation"]
    encoded=canonical(grant)
    db=connect(path,identity,"actuator")
    try:
        db.execute("BEGIN IMMEDIATE")
        row=db.execute("SELECT grant FROM effects WHERE tenant=? AND operation=?",key).fetchone()
        if row is None:
            db.execute("INSERT INTO effects VALUES(?,?,?,?)",(*key,encoded,request["amount"]))
        elif row[0]!=encoded:
            raise ValueError("conflicting operation")
        db.commit()
        # If signing or delivery fails, identical dispatch recovers the record.
        if public_key(receipt_private).hex()!=identity["receipt_public"]:
            raise ValueError("receipt signer changed")
        return sign(receipt_private,RECEIPT,receipt_payload(grant))
    finally:
        db.close()
