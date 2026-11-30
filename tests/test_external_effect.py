# SPDX-License-Identifier: Apache-2.0
import concurrent.futures
import hashlib
from pathlib import Path
import secrets
import sqlite3
import subprocess
import sys
import tempfile
import unittest

from runtime.mediation.effect_protocol import canonical, decode, seal
from runtime.mediation.external_coordinator import Coordinator


class ExternalEffectTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.control = Path(self.tmp.name)/"control.sqlite"
        self.effect = Path(self.tmp.name)/"effect.sqlite"
        self.token = secrets.token_urlsafe(32)
        self.grant,self.receipt = secrets.token_bytes(32),secrets.token_bytes(32)
        self.principals = (("tenant","subject",hashlib.sha256(self.token.encode()).digest()),)
        self.limits = (("tenant",100,70000,"baseline"),)
        self.coordinator = self.reopen()

    def reopen(self):
        return Coordinator(self.control,self.principals,self.limits,self.grant,self.receipt)

    def request(self, op, amount=10, **changes):
        return dict(tenant="tenant",subject="subject",operation=op,amount=amount,
                    spam_ppm=0,assumption="baseline") | changes

    def transport(self, envelope):
        result = subprocess.run([sys.executable,"-m","runtime.mediation.local_actuator",str(self.effect)],
            input=canonical(envelope),capture_output=True,timeout=20,
            env={"PF_REFERENCE_GRANT_KEY":self.grant.hex(),"PF_REFERENCE_RECEIPT_KEY":self.receipt.hex()})
        if result.returncode:
            raise ValueError("actuator failure")
        return decode(result.stdout)

    def read(self, path, query):
        with sqlite3.connect(path.as_uri()+"?mode=ro",uri=True) as db:
            return db.execute(query).fetchall()

    def effects(self):
        return self.read(self.effect,"SELECT operation,amount FROM effects ORDER BY operation") if self.effect.exists() else []

    def statuses(self):
        return self.read(self.control,"SELECT operation,status,reason FROM operations ORDER BY operation")

    def run_request(self, obj, transport=None):
        return self.coordinator.run(self.token,obj,self.transport if transport is None else transport)

    def test_authorized_effect_and_policy_denials(self):
        self.assertEqual(self.run_request(self.request("ok",60))[0],"committed")
        for obj,reason in [(self.request("budget",41),"budget_limit"),
                           (self.request("spam",1,spam_ppm=70001),"spam_limit"),
                           (self.request("drift",1,assumption="changed"),"assumption_drift")]:
            self.assertEqual(self.run_request(obj),("denied",reason))
        self.assertEqual(self.effects(),[("ok",60)])
        self.assertEqual(len(self.statuses()),4)

    def test_lost_ack_after_real_commit_and_restart(self):
        def lose_ack(grant):
            self.transport(grant)
            raise OSError("fixture lost response")
        request=self.request("lost",70)
        self.assertEqual(self.run_request(request,lose_ack)[0],"pending")
        self.assertEqual(self.effects(),[("lost",70)])
        self.assertEqual(self.statuses(),[("lost","pending","reserved")])
        self.coordinator=self.reopen()
        self.assertEqual(self.run_request(self.request("over",31)),("denied","budget_limit"))
        self.assertEqual(self.run_request(request)[0],"committed")
        self.assertEqual(self.effects(),[("lost",70)])
        self.assertEqual(self.statuses()[0],("lost","committed","committed"))

    def test_before_dispatch_failure_reserves_and_recovers(self):
        def fail(_):
            raise TimeoutError()
        obj=self.request("pending",100)
        self.assertEqual(self.run_request(obj,fail)[0],"pending")
        self.assertEqual(self.effects(),[])
        self.assertEqual(self.run_request(self.request("other",1)),("denied","budget_limit"))
        self.assertEqual(self.run_request(obj)[0],"committed")
        self.assertEqual(self.effects(),[("pending",100)])

    def test_invalid_identity_grant_receipt_and_operation_conflict(self):
        obj=self.request("one",40)
        self.assertEqual(self.coordinator.run("x"*32,obj,self.transport)[0],"denied")
        self.assertEqual(self.run_request(self.request("wrong",subject="another"))[0],"denied")
        forged=seal(b"x"*32,b"pf-local-grant-v1",obj)
        with self.assertRaises(ValueError):
            self.transport(forged)
        self.assertEqual(self.effects(),[])
        def wrong_receipt(grant):
            self.transport(grant)
            return seal(self.receipt,b"pf-local-receipt-v1",{"status":"committed","request_digest":"0"*64})
        self.assertEqual(self.run_request(obj,wrong_receipt)[0],"pending")
        self.assertEqual(self.run_request(self.request("one",41)),("denied","operation_conflict"))
        self.assertEqual(self.run_request(obj)[0],"committed")
        self.assertEqual(self.effects(),[("one",40)])

    def test_concurrent_reservation_and_duplicate_dispatch(self):
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            results=list(pool.map(lambda n:self.run_request(self.request("op"+str(n),30)),range(8)))
        self.assertEqual(sum(r[0]=="committed" for r in results),3)
        self.assertEqual(sum(r[0]=="denied" for r in results),5)
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            duplicates=list(pool.map(lambda _:self.run_request(self.request("final",10)),range(8)))
        self.assertTrue(all(r[0]=="committed" for r in duplicates))
        self.assertEqual(len(self.effects()),4)
        self.assertEqual(sum(amount for _,amount in self.effects()),100)

    def test_actual_subprocess_timeout_and_unauthenticated_receipt(self):
        def timeout_transport(_):
            subprocess.run([sys.executable,"-c","import time; time.sleep(2)"],
                           timeout=0.05,capture_output=True,check=True)
        obj=self.request("timeout",30)
        self.assertEqual(self.run_request(obj,timeout_transport)[0],"pending")
        self.assertEqual(self.effects(),[])
        def fake_receipt(_):
            return seal(b"f"*32,b"pf-local-receipt-v1",
                        {"status":"committed","request_digest":"0"*64})
        self.assertEqual(self.run_request(obj,fake_receipt)[0],"pending")
        self.assertEqual(self.effects(),[])
        self.assertEqual(self.run_request(obj)[0],"committed")
        self.assertEqual(self.effects(),[("timeout",30)])

    def test_actuator_rejects_conflicting_signed_grant(self):
        first=self.request("direct",20)
        self.transport(seal(self.grant,b"pf-local-grant-v1",first))
        with self.assertRaises(ValueError):
            self.transport(seal(self.grant,b"pf-local-grant-v1",self.request("direct",21)))
        self.assertEqual(self.effects(),[("direct",20)])


if __name__ == "__main__":
    unittest.main()
