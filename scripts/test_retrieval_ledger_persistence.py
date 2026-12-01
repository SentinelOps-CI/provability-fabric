#!/usr/bin/env python3
"""Actual producer-to-ledger experiment, restricted to disposable CI databases.

The owner independently observes exact persisted bytes after real gateway
responses. No mocked receipt service, no injected successful acknowledgment.
"""
from __future__ import annotations

import base64
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from urllib.request import urlopen

from retrieval_auth_smoke import claims_for, sign_token, verifier_key_map, request_gateway, ISSUER
from test_retrieval_postgres_http import verify_receipt, ADMIN, APP, ROOT

LEDGER_OWNER = "postgresql://postgres:testpass@127.0.0.1:5432/pf_receipt_fixture"
LEDGER_APP = "postgresql://pf_receipt_ci:testpass@127.0.0.1:5432/pf_receipt_fixture"
LEDGER = "http://127.0.0.1:18410"
GATEWAY = "http://127.0.0.1:18082"


def sql(statement: str, url: str = LEDGER_OWNER) -> str:
    return subprocess.run(["psql", "-X", "-qAt", "-v", "ON_ERROR_STOP=1", url, "-c", statement],
                          check=True, capture_output=True, text=True, timeout=15).stdout.strip()


def openssl(*args: str) -> bytes:
    return subprocess.run(["openssl", *args], check=True, capture_output=True, timeout=15).stdout


@contextmanager
def running(command, cwd, env, origin, logfile):
    with logfile.open("w+") as log:
        child = subprocess.Popen(command, cwd=cwd, env=env, stdout=log, stderr=log)
        try:
            for _ in range(120):
                assert child.poll() is None, "service exited before readiness"
                try:
                    with urlopen(origin + "/health", timeout=1) as reply:
                        if reply.status == 200:
                            break
                except OSError:
                    time.sleep(0.25)
            else:
                raise RuntimeError("service readiness deadline")
            yield
            assert child.poll() is None, "service exited unexpectedly"
        finally:
            child.terminate()
            try:
                child.wait(timeout=10)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait(timeout=5)
            if sys.exc_info()[0] is not None:
                log.seek(0)
                # Only fixture credentials are present; still avoid logging URLs.
                print(log.read()[-12000:].replace(LEDGER_APP, "[fixture URL]")
                      .replace(APP, "[fixture URL]"), file=sys.stderr)


def canonical(receipt):
    signed = {k: receipt[k] for k in ("receipt_id", "tenant", "subject_id",
              "query_hash", "index_shard", "timestamp", "result_hash")}
    signed["signature"] = ""
    for k in ("result_count", "query_time_ms"):
        if receipt[k] != 0:
            signed[k] = receipt[k]
    return json.dumps(signed, sort_keys=True, separators=(",", ":"))


def snapshot():
    return json.loads(sql("""SELECT COALESCE(json_agg(row_to_json(r) ORDER BY r."receiptId"), '[]')
      FROM (SELECT "tenantId","receiptId","payload","signature","signerFingerprint"
            FROM "RetrievalReceipt") r"""))


def main():
    if (os.environ.get("GITHUB_ACTIONS") != "true"
            or os.environ.get("PF_RECEIPT_CROSS_SERVICE_FIXTURE") != "1"
            or os.environ.get("PF_POSTGRES_TEST_ADMIN_URL") != ADMIN
            or os.environ.get("PF_POSTGRES_TEST_APP_URL") != APP):
        raise RuntimeError("requires exact disposable CI fixture")
    sql("""BEGIN;
      CREATE ROLE pf_receipt_ci LOGIN NOSUPERUSER NOCREATEDB NOCREATEROLE NOINHERIT NOBYPASSRLS PASSWORD 'testpass';
      GRANT CONNECT ON DATABASE pf_receipt_fixture TO pf_receipt_ci;
      GRANT USAGE ON SCHEMA public TO pf_receipt_ci;
      GRANT SELECT ON TABLE "Tenant" TO pf_receipt_ci;
      GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE "Capsule","PremiumQuote","UsageEvent","TenantInvoice" TO pf_receipt_ci;
      GRANT SELECT, INSERT ON TABLE "RetrievalReceipt" TO pf_receipt_ci;
      INSERT INTO "Tenant" ("id","name","auth0Id","updatedAt") VALUES
        ('internal-a','Receipt A','tenant-a',CURRENT_TIMESTAMP),
        ('internal-b','Receipt B','tenant-b',CURRENT_TIMESTAMP);
      COMMIT;""")
    assert snapshot() == []
    with tempfile.TemporaryDirectory(prefix="pf-receipt-cross-") as temp:
        directory = Path(temp)
        issuer, signer_a, signer_b, public_a, public_b = [directory / name for name in
            ("issuer.pem", "a.pem", "b.pem", "a-public.pem", "b-public.pem")]
        for key in (issuer, signer_a, signer_b):
            openssl("genpkey", "-algorithm", "Ed25519", "-out", str(key))
            key.chmod(0o600)
        for key, pub in ((signer_a, public_a), (signer_b, public_b)):
            openssl("pkey", "-in", str(key), "-pubout", "-out", str(pub))
        keys = {tenant: openssl("pkey", "-pubin", "-in", str(pub), "-outform", "DER")
                for tenant, pub in (("tenant-a", public_a), ("tenant-b", public_b))}
        trust = json.dumps([{"tenant": tenant, "publicKey": base64.b64encode(der).decode()}
                            for tenant, der in keys.items()])
        common = os.environ.copy()
        for name in ("DATABASE_URL", "PF_POSTGRES_TEST_ADMIN_URL", "PF_POSTGRES_TEST_APP_URL",
                     "RECEIPT_SIGNING_KEY", "RECEIPT_SIGNING_KEY_PATH",
                     "PF_RETRIEVAL_RECEIPT_KEYS_JSON", "PF_TRUST_ROOT_PEM"):
            common.pop(name, None)
        ledger_env = {**common, "DATABASE_URL": LEDGER_APP + "?schema=public",
                      "PROFILE": "production", "NODE_ENV": "production", "PORT": "18410",
                      "AUTH0_DOMAIN": "receipt-fixture.invalid", "AUTH0_AUDIENCE": "receipt-fixture",
                      "PF_RETRIEVAL_RECEIPT_KEYS_JSON": trust, "PF_ENFORCE_DSSE": "0"}
        gateway_env = {**common, "RETRIEVAL_POSTGRES_URL": APP,
                       "RETRIEVAL_LISTEN_ADDR": "127.0.0.1:18082",
                       "RETRIEVAL_JWT_VERIFY_KEYS_JSON": json.dumps(verifier_key_map(issuer)),
                       "RETRIEVAL_JWT_ISSUER": ISSUER, "RETRIEVAL_RECEIPT_DELIVERY": "required",
                       "LEDGER_ENDPOINT": LEDGER}
        def ledger():
            return running(["node", "dist/index.js"], ROOT / "runtime/ledger", ledger_env,
                           LEDGER, directory / "ledger.log")
        def gateway(key):
            return running([ROOT / "target/debug/retrieval-gateway"], ROOT / "runtime/retrieval-gateway",
                           {**gateway_env, "RECEIPT_SIGNING_KEY_PATH": str(key)},
                           GATEWAY, directory / "gateway.log")
        def query(tenant, status, pub=None):
            claims = claims_for(tenant, "receipt-subject", int(time.time()))
            request = {"query": "integration-query", "tenant": tenant, "subject_id": "receipt-subject",
                       "capability_token": sign_token(issuer, claims), "labels_filter": ["public"], "limit": 10}
            code, response = request_gateway(GATEWAY + "/query", request)
            assert code == status, (tenant, code, status)
            if status != 200:
                assert response == {}, "failed delivery disclosed query output"
                return
            assert [r["document_id"] for r in response["results"]] == [
                "a-public" if tenant == "tenant-a" else "b-public"]
            verify_receipt(response, request, pub, directory)
            receipt = response["receipt"]
            actual = [r for r in snapshot() if r["receiptId"] == receipt["receipt_id"]]
            assert actual == [{"tenantId": "internal-" + tenant[-1], "receiptId": receipt["receipt_id"],
                               "payload": canonical(receipt), "signature": receipt["sig"],
                               "signerFingerprint": hashlib.sha256(keys[tenant]).hexdigest()}]
            return receipt

        with ledger():
            with gateway(signer_a):
                a = query("tenant-a", 200, public_a)
                assert len(snapshot()) == 1
                query("tenant-b", 503)  # valid JWT, wrong producer key for this tenant
                assert len(snapshot()) == 1
            with gateway(signer_b):
                b = query("tenant-b", 200, public_b)
                original = snapshot()
                assert len(original) == 2
                assert request_gateway(LEDGER + "/receipts", {**b, "subject_id": "tampered"})[0] == 403
                assert snapshot() == original
                sql('REVOKE INSERT ON "RetrievalReceipt" FROM pf_receipt_ci')
                try:
                    query("tenant-b", 503)
                    assert snapshot() == original
                finally:
                    sql('GRANT INSERT ON "RetrievalReceipt" TO pf_receipt_ci')
            assert sql('SELECT count(*) FROM "RetrievalReceipt"', LEDGER_APP) == "0"
            assert sql("""BEGIN; SET LOCAL app.tenant_id='internal-a';
                        SELECT count(*) FROM "RetrievalReceipt"; COMMIT;""", LEDGER_APP) == "1"
        print("PASS real producer, exact persisted bytes, cross-tenant signer denial, database denial and RLS")

        with gateway(signer_a):
            query("tenant-a", 503)  # actual ledger is down
            assert snapshot() == original
            with ledger():
                code, ack = request_gateway(LEDGER + "/receipts", a)
                assert code == 200 and ack == {"contract": "pf-retrieval-receipt-v1",
                                                "receipt_id": a["receipt_id"], "persisted": True}
                assert snapshot() == original
                query("tenant-a", 200, public_a)
                assert len(snapshot()) == 3
        print("PASS outage withholding, restart persistence, exact replay and recovered delivery")


if __name__ == "__main__":
    main()
