#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Nonvacuous cross-service authority controls for disposable Compose only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from retrieval_auth_smoke import claims_for, request_gateway, sign_token
from test_retrieval_postgres_http import verify_receipt

BASE = "http://127.0.0.1:8080/query"
EVIDENCE = "http://127.0.0.1:8004/api/v1/evidence/search"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("tokens", type=Path)
    parser.add_argument("issuer", type=Path)
    parser.add_argument("receipt_public", type=Path)
    parser.add_argument("phase", choices=("initial","reclassified","restored"))
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise RuntimeError("disposable CI campaign only")
    tokens = json.loads(args.tokens.read_text())
    observations = []

    def evidence(label, token, request, status, tenant=None):
        req = Request(EVIDENCE, method="POST", data=json.dumps(request).encode(),
                      headers={"Content-Type":"application/json","Authorization":"Bearer "+token})
        try:
            with urlopen(req, timeout=10) as response:
                code, raw = response.status, response.read(2_000_001)
        except HTTPError as exc:
            code, raw = exc.code, exc.read(2_000_001)
        assert code == status and len(raw) <= 2_000_000, (label,code,status)
        response = json.loads(raw)
        if status == 200:
            assert response["total"] == 1 and len(response["certificates"]) == 1
            record = response["certificates"][0]
            assert record["tenant_id"] == tenant and record["session_id"] == "compose-session"
        else:
            assert "certificates" not in response, label
        observations.append({"case":label,"status":code,"response":response,
                             "credential_sha256":hashlib.sha256(token.encode()).hexdigest()})

    def retrieval(label, payload, status, expected=()):
        code, response = request_gateway(BASE,payload)
        assert code == status, (label,code,status)
        if status == 200:
            observed = [r["document_id"] for r in response["results"]]
            assert sorted(observed) == sorted(expected), (label,observed)
            assert all(r["labels"] == ["public"] for r in response["results"]), label
            verify_receipt(response,payload,args.receipt_public,args.report.parent)
        else:
            assert response == {}, (label,"unexpected protected output")
        observations.append({"case":label,"status":code,"response":response,
                             "request":{k:v for k,v in payload.items() if k!="capability_token"},
                             "credential_sha256":hashlib.sha256(payload["capability_token"].encode()).hexdigest()})

    payloads = {}
    for key in ("a","b"):
        tenant = "tenant-"+key
        claims = claims_for(tenant,"user_combined",int(time.time()))
        jwt = sign_token(args.issuer,claims)
        payload = {"query":"combined fixture", "tenant":tenant,"subject_id":"user_combined",
                   "capability_token":jwt,"labels_filter":["public"],"limit":10}
        payloads[key] = payload
        expected = ["a-public"] if args.phase == "reclassified" else ["a-public","a-change"]
        retrieval("retrieval-"+key,payload,200,expected if key=="a" else ["b-public"])
        retrieval("evidence-token-in-retrieval-"+key,{**payload,"capability_token":tokens[key]},403)
        evidence("evidence-"+key,tokens[key],{},200,tenant)
        evidence("retrieval-token-in-evidence-"+key,jwt,{},401)
    a = payloads["a"]
    retrieval("retrieval-tenant-substitution",{**a,"tenant":"tenant-b"},403)
    retrieval("retrieval-label-substitution",{**a,"labels_filter":["private"]},403)
    evidence("evidence-tenant-substitution",tokens["a"],{"tenant_id":"tenant-b"},403)
    assert len(observations)==11
    with args.report.open("x",encoding="utf-8") as stream:
        json.dump({"contract":"pf-combined-seeded-authority-v1","phase":args.phase,
                   "observations":observations},stream,sort_keys=True,indent=2)
        stream.write("\n")
    print("PASS",args.phase,"11 observed HTTP outcomes, signed nonempty retrieval and isolated evidence")


if __name__ == "__main__":
    main()
