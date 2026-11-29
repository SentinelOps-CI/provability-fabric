#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Test credential non-substitutability against actual local Compose endpoints.

This is an admission-boundary control, not a seeded retrieval-isolation or
production issuance claim. The retrieval and evidence tests separately establish
positive controls before this script runs.
"""
import argparse
import json
import time
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from retrieval_auth_smoke import claims_for, request_gateway, sign_token


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_tokens", type=Path)
    parser.add_argument("retrieval_key", type=Path)
    args = parser.parse_args()
    evidence_token = json.loads(args.evidence_tokens.read_text(encoding="utf-8"))["a"]
    # Keep the tenant constant across both requests; change only credential type.
    claims = claims_for("tenant-a", "user_smoke", int(time.time()))
    retrieval_token = sign_token(args.retrieval_key, claims)
    retrieval_url = "http://127.0.0.1:8080/query"
    payload = {
        "query": "synthetic cross-service credential control",
        "tenant": "tenant-a", "subject_id": "user_smoke",
        "capability_token": retrieval_token, "labels_filter": ["public"], "limit": 10,
    }
    status, _ = request_gateway(retrieval_url, payload)
    assert status == 200, ("retrieval positive control", status)
    status, _ = request_gateway(retrieval_url, {**payload, "capability_token": evidence_token})
    assert status == 403, ("evidence credential admitted by retrieval", status)

    def evidence_search(token: str) -> int:
        request = Request(
            "http://127.0.0.1:8004/api/v1/evidence/search",
            data=b'{"tenant_id":"tenant-a"}', method="POST",
            headers={"Content-Type": "application/json", "Authorization": "Bearer " + token},
        )
        try:
            with urlopen(request, timeout=10) as response:
                return response.status
        except HTTPError as exc:
            return exc.code

    status = evidence_search(evidence_token)
    assert status == 200, ("evidence positive control", status)
    status = evidence_search(retrieval_token)
    assert status == 401, ("retrieval credential admitted by evidence", status)
    print("PASS: both positive controls and cross-service credential rejection")


if __name__ == "__main__":
    main()
