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

from runtime.mediation.effect_protocol import canonical,decode
from runtime.mediation.signed_protocol import binding,grant_payload,receipt_payload,public_key,sign,verify,GRANT,RECEIPT
from runtime.mediation.signed_store import provision
from runtime.mediation.signed_engine import SignedCoordinator


class SignedEffectTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)
        self.control=self.root/"control.sqlite"
        self.effect=self.root/"effect.sqlite"
        self.grant=self.key("grant")
        self.receipt=self.key("receipt")
        self.other=self.key("other")
        self.grant_pub=public_key(self.grant)
        self.receipt_pub=public_key(self.receipt)
        self.identity=binding("fixture",self.grant_pub,self.receipt_pub)
        self.token=secrets.token_urlsafe(32)
        self.principals=(("tenant","subject",hashlib.sha256(self.token.encode()).digest()),)
        provision(self.control,self.identity,"coordinator",(("tenant",100,70000,"baseline"),))
        provision(self.effect,self.identity,"actuator")
        self.coordinator=self.reopen()

    def key(self,name):
        path=self.root/(name+".pem")
        subprocess.run(["openssl","genpkey","-algorithm","ED25519","-out",str(path)],
                       check=True,capture_output=True,timeout=10)
        return path

    def reopen(self):
        return SignedCoordinator(self.control,"fixture",self.principals,self.grant,self.receipt_pub)

    def request(self,op,amount=10,**kw):
        return dict(tenant="tenant",subject="subject",operation=op,amount=amount,
                    spam_ppm=0,assumption="baseline") | kw

    def transport(self,envelope,*,deployment="fixture",path=None,grant_public=None,receipt_private=None):
        result=subprocess.run([sys.executable,"-m","runtime.mediation.signed_actuator",str(self.effect if path is None else path)],
            input=canonical(envelope),capture_output=True,timeout=20,
            env={"PF_REFERENCE_DEPLOYMENT":deployment,
                 "PF_REFERENCE_GRANT_PUBLIC":(self.grant_pub if grant_public is None else grant_public).hex(),
                 "PF_REFERENCE_RECEIPT_PRIVATE":str(self.receipt if receipt_private is None else receipt_private)})
        if result.returncode:
            raise ValueError("actuator failure")
        return decode(result.stdout)

    def read(self,path,query):
        with sqlite3.connect(path.as_uri()+"?mode=ro",uri=True) as db:
            return db.execute(query).fetchall()

    def effects(self):
        return self.read(self.effect,"SELECT operation,amount FROM effects ORDER BY operation")

    def run_request(self,request,transport=None):
        return self.coordinator.run(self.token,request,self.transport if transport is None else transport)

    def test_independent_signature_and_durable_receipt(self):
        obj=self.request("ok",40)
        self.assertEqual(self.run_request(obj),("committed","committed"))
        grant,receipt=self.read(self.control,"SELECT grant,receipt FROM operations")[0]
        self.assertEqual(decode(grant),grant_payload(self.identity,obj))
        self.assertEqual(verify(self.receipt_pub,RECEIPT,decode(receipt)),receipt_payload(decode(grant)))
        with self.assertRaises(ValueError):
            verify(self.grant_pub,RECEIPT,decode(receipt))
        public_file=self.root/"public.der"
        public_file.write_bytes(self.receipt_pub)
        with self.assertRaises(ValueError):
            sign(public_file,RECEIPT,receipt_payload(decode(grant)))
        self.assertEqual(self.effects(),[("ok",40)])

    def test_lost_ack_restart_and_conflict(self):
        obj=self.request("lost",70)
        def lose(envelope):
            self.transport(envelope)
            raise OSError("fixture lost acknowledgment")
        self.assertEqual(self.run_request(obj,lose)[0],"pending")
        self.assertEqual(self.effects(),[("lost",70)])
        self.coordinator=self.reopen()
        self.assertEqual(self.run_request(self.request("over",31)),("denied","budget_limit"))
        self.assertEqual(self.run_request(self.request("lost",71)),("denied","operation_conflict"))
        self.assertEqual(self.run_request(obj)[0],"committed")
        self.assertEqual(self.run_request(obj)[0],"committed")
        self.assertEqual(self.effects(),[("lost",70)])

    def test_wrong_signer_domain_deployment_and_store(self):
        obj=self.request("direct")
        grant=grant_payload(self.identity,obj)
        valid=sign(self.grant,GRANT,grant)
        for envelope in (sign(self.other,GRANT,grant),sign(self.grant,RECEIPT,grant)):
            with self.assertRaises(ValueError):
                self.transport(envelope)
        with self.assertRaises(ValueError):
            self.transport(valid,deployment="other")
        with self.assertRaises(ValueError):
            self.transport(valid,receipt_private=self.other)
        with self.assertRaises(ValueError):
            self.transport(valid,path=self.control)
        other_store=self.root/"other.sqlite"
        provision(other_store,binding("other",self.grant_pub,self.receipt_pub),"actuator")
        with self.assertRaises(ValueError):
            self.transport(valid,path=other_store)
        self.assertEqual(self.effects(),[])
        self.assertEqual(self.read(other_store,"SELECT * FROM effects"),[])

    def test_missing_store_never_recreated(self):
        obj=self.request("pending")
        self.effect.unlink()
        self.assertEqual(self.run_request(obj)[0],"pending")
        self.assertFalse(self.effect.exists())
        self.control.unlink()
        with self.assertRaises(sqlite3.Error):
            self.reopen()
        self.assertFalse(self.control.exists())

    def test_forged_receipt_and_tampered_journal(self):
        obj=self.request("one")
        def forge(envelope):
            return sign(self.grant,RECEIPT,receipt_payload(envelope["payload"]))
        self.assertEqual(self.run_request(obj,forge)[0],"pending")
        self.assertEqual(self.effects(),[])
        self.assertEqual(self.run_request(obj)[0],"committed")
        with sqlite3.connect(self.control) as db:
            db.execute("UPDATE operations SET receipt=?", (b'{}',))
        with self.assertRaises(ValueError):
            self.run_request(obj)
        self.assertEqual(self.effects(),[("one",10)])

    def test_policy_and_concurrent_reservations(self):
        self.assertEqual(self.run_request(self.request("drift",assumption="changed")),("denied","assumption_drift"))
        self.assertEqual(self.run_request(self.request("spam",spam_ppm=70001)),("denied","spam_limit"))
        self.assertEqual(self.coordinator.run("x"*32,self.request("forged"),self.transport)[0],"denied")
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            result=list(pool.map(lambda n:self.run_request(self.request("op"+str(n),30)),range(6)))
        self.assertEqual(sum(r[0]=="committed" for r in result),3)
        self.assertEqual(sum(r[0]=="denied" for r in result),3)
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            result=list(pool.map(lambda _:self.run_request(self.request("final",10)),range(4)))
        self.assertTrue(all(r[0]=="committed" for r in result))
        self.assertEqual(len(self.effects()),4)
        self.assertEqual(sum(amount for _,amount in self.effects()),100)


if __name__=="__main__":
    unittest.main()
