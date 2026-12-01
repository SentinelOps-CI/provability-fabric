# SPDX-License-Identifier: Apache-2.0
"""Disposable Linux UID boundary test. Must run as root on a disposable runner."""
import hashlib
import os
from pathlib import Path
import secrets
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest

from runtime.mediation.effect_protocol import canonical,decode
from runtime.mediation.signed_protocol import binding,public_key,grant_payload,sign,GRANT,verify,RECEIPT,receipt_payload
from runtime.mediation.signed_store import provision

COORD=65530
ACT=65531
OUTSIDER=65532
ROOT=Path(__file__).resolve().parents[1]


class RoleIsolationTests(unittest.TestCase):
    def setUp(self):
        if os.geteuid()!=0 or not sys.platform.startswith("linux"):
            self.fail("Linux root fixture required; do not skip isolation qualification")
        self.tmp=tempfile.TemporaryDirectory(prefix="pf-role-",dir="/tmp")
        self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)
        self.root.chmod(0o755)
        self.source=self.root/"runtime"/"mediation"
        shutil.copytree(ROOT/"runtime"/"mediation",self.source,
                        ignore=shutil.ignore_patterns("__pycache__"))
        for path in self.source.rglob("*"):
            path.chmod(0o755 if path.is_dir() else 0o644)
        self.source.parent.chmod(0o755)
        self.source.chmod(0o755)
        self.client=self.root/"client.py"
        shutil.copyfile(ROOT/"tests"/"fixtures"/"signed_role_client.py",self.client)
        self.client.chmod(0o644)
        self.cdir=self.root/"coordinator"
        self.adir=self.root/"actuator"
        self.sockdir=self.root/"socket"
        for path in (self.cdir,self.adir,self.sockdir):
            path.mkdir(mode=0o700)
        self.grant=self.cdir/"grant.pem"
        self.receipt=self.adir/"receipt.pem"
        for path in (self.grant,self.receipt):
            subprocess.run(["openssl","genpkey","-algorithm","ED25519","-out",str(path)],
                           check=True,capture_output=True,timeout=10)
            path.chmod(0o600)
        self.grant_pub=public_key(self.grant)
        self.receipt_pub=public_key(self.receipt)
        self.identity=binding("isolation-fixture",self.grant_pub,self.receipt_pub)
        self.control=self.cdir/"control.sqlite"
        self.effect=self.adir/"effect.sqlite"
        provision(self.control,self.identity,"coordinator",(("tenant",100,70000,"baseline"),))
        provision(self.effect,self.identity,"actuator")
        for directory,uid in ((self.cdir,COORD),(self.adir,ACT),(self.sockdir,ACT)):
            for p in directory.iterdir():
                p.chmod(0o600)
                os.chown(p,uid,uid)
            os.chown(directory,uid,uid)
        self.sockdir.chmod(0o755)
        self.sock=self.sockdir/"effect.sock"
        self.token=secrets.token_urlsafe(32)
        self.env={"PATH":"/usr/bin:/bin","PYTHONPATH":str(self.root),"PYTHONDONTWRITEBYTECODE":"1"}
        self.server=subprocess.Popen([sys.executable,"-m","runtime.mediation.signed_socket",str(self.sock),str(self.effect)],
            cwd=self.root,env=self.env|{"PF_REFERENCE_DEPLOYMENT":"isolation-fixture",
                "PF_REFERENCE_COORDINATOR_UID":str(COORD),
                "PF_REFERENCE_GRANT_PUBLIC":self.grant_pub.hex(),
                "PF_REFERENCE_RECEIPT_PRIVATE":str(self.receipt)},
            user=ACT,group=ACT,extra_groups=[],umask=0o077,
            stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        self.addCleanup(self.stop)
        for _ in range(100):
            if self.server.poll() is not None:
                self.fail("actuator failed at startup")
            if self.sock.exists():
                break
            time.sleep(0.05)
        else:
            self.fail("actuator socket not ready")

    def stop(self):
        if self.server.poll() is None:
            self.server.terminate()
            try:
                self.server.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.server.kill()
                self.server.wait(timeout=5)

    def as_user(self,uid,args,*,env=None,data=None):
        return subprocess.run([sys.executable,*args],cwd=self.root,env=self.env|(env or {}),
            user=uid,group=uid,extra_groups=[],umask=0o077,input=data,capture_output=True,timeout=25)

    def request(self,op,amount=10,**kw):
        return dict(tenant="tenant",subject="subject",operation=op,amount=amount,
                    spam_ppm=0,assumption="baseline") | kw

    def run_request(self,obj,drop_ack=False):
        result=self.as_user(COORD,[str(self.client)],env={
            "PF_REFERENCE_CONTROL":str(self.control),"PF_REFERENCE_GRANT_PRIVATE":str(self.grant),
            "PF_REFERENCE_RECEIPT_PUBLIC":self.receipt_pub.hex(),"PF_REFERENCE_SOCKET":str(self.sock),
            "PF_REFERENCE_TOKEN_DIGEST":hashlib.sha256(self.token.encode()).hexdigest()},
            data=canonical({"token":self.token,"request":obj,"drop_ack":drop_ack}))
        self.assertEqual(result.returncode,0,result.stderr.decode(errors="replace")[:1000])
        return decode(result.stdout)

    def read(self,path,query):
        with sqlite3.connect(path.as_uri()+"?mode=ro",uri=True) as db:
            return db.execute(query).fetchall()

    def test_os_key_and_store_isolation_and_peer_authentication(self):
        probe=("import os,sys; assert os.getuid()==int(sys.argv[1]); "
               "assert os.getgroups()==[]; "
               "assert all(not os.access(p,os.R_OK|os.W_OK) for p in sys.argv[2:]); "
               "assert all(not os.access(p,os.R_OK) and not os.access(p,os.W_OK) for p in sys.argv[2:])")
        for uid,paths in ((COORD,(self.receipt,self.effect)),(ACT,(self.grant,self.control))):
            result=self.as_user(uid,["-c",probe,str(uid),*map(str,paths)])
            self.assertEqual(result.returncode,0,result.stderr.decode(errors="replace")[:1000])
        # Even a valid signed grant cannot cross the socket from an unrelated UID.
        grant=sign(self.grant,GRANT,grant_payload(self.identity,self.request("outside")))
        code=("import sys; from runtime.mediation.effect_protocol import decode; "
              "from runtime.mediation.signed_socket import exchange; "
              "exchange(sys.argv[1],decode(sys.stdin.buffer.read()))")
        result=self.as_user(OUTSIDER,["-c",code,str(self.sock)],data=canonical(grant))
        self.assertNotEqual(result.returncode,0)
        self.assertEqual(self.read(self.effect,"SELECT operation FROM effects"),[])
        self.assertEqual(self.run_request(self.request("ok",30)),["committed","committed"])
        self.assertEqual(self.read(self.effect,"SELECT operation,amount FROM effects"),[("ok",30)])

    def test_lost_ack_recovery_under_separate_uids(self):
        obj=self.request("lost",70)
        self.assertEqual(self.run_request(obj,True)[0],"pending")
        self.assertEqual(self.read(self.effect,"SELECT operation,amount FROM effects"),[("lost",70)])
        self.assertEqual(self.read(self.control,"SELECT status FROM operations"),[("pending",)])
        self.assertEqual(self.run_request(self.request("over",31)),["denied","budget_limit"])
        self.assertEqual(self.run_request(obj),["committed","committed"])
        self.assertEqual(self.read(self.effect,"SELECT operation,amount FROM effects"),[("lost",70)])
        grant,receipt=self.read(self.control,"SELECT grant,receipt FROM operations WHERE operation='lost'")[0]
        self.assertEqual(verify(self.receipt_pub,RECEIPT,decode(receipt)),receipt_payload(decode(grant)))


if __name__=="__main__":
    unittest.main()
