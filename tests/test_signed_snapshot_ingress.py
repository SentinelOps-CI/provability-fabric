# SPDX-License-Identifier: Apache-2.0
"""Separate signed-profile native qualification using actual transport and read."""
import base64
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import unittest

import test_snapshot_ingress as ingress
from test_snapshot_ingress import WORKLOAD, OTHER
from unittest.mock import patch
from runtime.mediation.bound_snapshot import transaction, grant_for
from runtime.mediation.snapshot_ingress import verify_commitment
from test_snapshot_role_isolation import SnapshotFixture, FileAccessObserver
from test_snapshot_live_monitor import LiveMonitorFixture
from test_snapshot_remote_ledger import RemoteLedgerFixture, ENABLED
from runtime.mediation.effect_protocol import canonical, digest
from runtime.mediation.kernel_approval import DOMAIN, verify_approval
from runtime.mediation.signed_protocol import public_key, openssl


def b64(raw):
    return base64.urlsafe_b64encode(raw).rstrip(b"=").decode("ascii")


@unittest.skipUnless(ENABLED, "dedicated disposable PostgreSQL qualification required")
class SignedIngressTests(RemoteLedgerFixture, LiveMonitorFixture, SnapshotFixture, unittest.TestCase):
    start_ingress=ingress.IngressTests.start_ingress
    stop_ingress=ingress.IngressTests.stop_ingress
    workload=ingress.IngressTests.workload

    def additional_authority(self):
        result=super().additional_authority()
        # The real Go producer uses the same independently provisioned
        # fixture scope and a fresh in-memory key. The original OpenSSL
        # fixture remains a separate qualification, not a fallback.
        self.approval_producer={"kind":"openssl-disposable-fixture"}
        if binary:=os.environ.get("PF_SNAPSHOT_GO_APPROVAL_BINARY"):
            scope={"deployment":"snapshot-isolation","policy_sha256":digest(self.policy),
                   "tenant":"tenant","subject":"alice","resource":"document",
                   "sha256":self.sha,"operation":"signed-op"}
            path=Path(binary)
            self.assertTrue(path.is_absolute() and path.is_file())
            process=subprocess.run([str(path),"-test.run","^TestBoundApprovalSnapshotProducer$","-test.v"],
                env={**os.environ,"PF_SNAPSHOT_APPROVAL_INPUT":json.dumps(scope,separators=(",",":"))},
                capture_output=True,check=True,timeout=30,text=True)
            prefix="PF_ACTUAL_KERNEL_APPROVAL="
            rows=[line[len(prefix):] for line in process.stdout.splitlines() if line.startswith(prefix)]
            self.assertEqual(len(rows),1)
            self.assertIn("--- PASS: TestBoundApprovalSnapshotProducer",process.stdout)
            self.approval=json.loads(rows[0])
            self.assertEqual(set(self.approval),{"public","plan","envelope"})
            self.approval_producer={"kind":"actual-go-kernel","binary_sha256":hashlib.sha256(path.read_bytes()).hexdigest()}
            return result|{"kernel_approval_digest":digest(self.approval)}
        # The fixture signer is distinct from every runtime role. Only its
        # public bytes and signed payload reach the actuator configuration.
        key=self.root/"kernel-fixture.pem"
        subprocess.run(["openssl","genpkey","-algorithm","ED25519","-out",str(key)],check=True,capture_output=True,timeout=10)
        policy=digest(self.policy)
        args={"operation":"signed-op","resource":"document","sha256":self.sha}
        plan={"plan_id":"signed-plan","tenant":"tenant","subject":{"id":"alice","caps":["snapshot"]},
              "input_channels":{"system":{"hash":"a"*64,"policy_hash":policy},
                                "user":{"content_hash":"b"*64,"quoted":True}},
              "system_prompt_hash":"a"*64,"steps":[{"tool":"snapshot","args":args,
                  "caps_required":["snapshot"],"labels_in":None,"labels_out":None}],
              "constraints":{"budget":2,"pii":False,"dp_epsilon":0},"allowed_operations":["snapshot"]}
        raw=canonical(plan)
        now=int(time.time())
        claims={"contract":"pf-kernel-approval-v1","deployment":"snapshot-isolation","policy_sha256":policy,
                "tenant":"tenant","subject":"alice","plan_id":"signed-plan","plan_sha256":hashlib.sha256(raw).hexdigest(),
                "issued_at":now,"expires_at":now+240,"decision":{"approved_steps":[
                    {"step_index":0,"tool":"snapshot","args":args}],"reason":"disposable fixture approval",
                    "valid":True,"errors":None,"warnings":None}}
        payload=canonical(claims)
        msg=self.root/"kernel-fixture-message"
        msg.write_bytes(DOMAIN+payload)
        sig=openssl(["pkeyutl","-sign","-rawin","-inkey",str(key),"-in",str(msg)])
        self.approval={"public":public_key(key)[-32:].hex(),"plan":b64(raw),
                       "envelope":{"payload":b64(payload),"signature":sig.hex()}}
        key.unlink()
        msg.unlink()
        return result|{"kernel_approval_digest":digest(self.approval)}

    def additional_actuator_config(self):
        return super().additional_actuator_config()|{"kernel_approval":self.approval}

    def test_signed_profile_full_transport_and_no_bypass(self):
        from test_snapshot_role_isolation import COORD
        self.ingress_dir=self.root/"ingress"
        self.ingress_dir.mkdir(mode=0o755)
        os.chown(self.ingress_dir,COORD,COORD)
        self.ingress_path=self.ingress_dir/"request.sock"
        self.ingress_cfg=self.root/"ingress.json"
        self.ingress=None
        self.addCleanup(self.stop_ingress)
        self.set_state()
        self.start_ingress()
        request=self.request("signed-op")
        observer=FileAccessObserver({"document":self.document})
        self.addCleanup(observer.close)
        with self.document.open("rb") as stream:
            self.assertEqual(stream.read(1),self.original[:1])
        self.assertEqual(observer.drain()["document"] & (observer.OPEN|observer.ACCESS),
                         observer.OPEN|observer.ACCESS)
        # Verify that the original reference profile cannot open this store.
        old={key:value for key,value in self.authority.items() if key!="kernel_approval_digest"}
        with self.assertRaises(ValueError):
            with transaction(self.effect,old,"actuator"):
                self.fail("protected store opened with legacy authority")
        claims=verify_approval(self.authority,self.approval,request,2,fresh=True)
        with patch("runtime.mediation.kernel_approval.time.time",return_value=claims["expires_at"]):
            with self.assertRaisesRegex(ValueError,"expired"):
                verify_approval(self.authority,self.approval,request,2,fresh=True)
            self.assertEqual(verify_approval(self.authority,self.approval,request,2,fresh=False),claims)
        # Prove missing or changed configuration fails the independently pinned digest.
        for changed in (None, self.approval|{"public":"0"*64}):
            with self.assertRaises(ValueError):
                verify_approval(self.authority,changed,request,2,fresh=True)
        wrong=copy.deepcopy(self.approval)
        wrong["envelope"]["signature"]="0"*128
        with self.assertRaises(ValueError):
            verify_approval(self.authority|{"kernel_approval_digest":digest(wrong)},wrong,request,2,fresh=True)
        with self.assertRaises(ValueError):
            verify_approval(self.authority,self.approval,request,3,fresh=True)
        # An otherwise valid coordinator signature and UID cannot authorize a
        # different operation; check actual inode observations and durable rows.
        result=self.direct_grant(self.request("not-signed"))
        self.assertNotEqual(result.returncode,0)
        self.assertEqual(observer.drain(),{})
        self.assertEqual(self.rows(self.effect),[])
        bad,content=self.workload(request,uid=OTHER)
        self.assertEqual(bad["outcome"]["status"],"denied")
        self.assertEqual(content,b"")
        self.assertEqual(observer.drain(),{})
        good,content=self.workload(request,uid=WORKLOAD)
        self.assertEqual(good["outcome"]["status"],"committed")
        self.assertEqual(content,self.original)
        observed=observer.drain()
        self.assertEqual(set(observed),{"document"})
        self.assertEqual(observed["document"] & (observer.OPEN|observer.ACCESS),
                         observer.OPEN|observer.ACCESS)
        self.assertEqual(len(self.rows(self.effect)),1)
        self.assertEqual(self.rows(self.control),self.rows(self.effect))
        again,content=self.workload(request,uid=WORKLOAD)
        self.assertEqual(again["outcome"]["status"],"committed")
        self.assertEqual(content,self.original)
        self.assertEqual(again["outcome"]["commitment"],good["outcome"]["commitment"])
        self.assertEqual(observer.drain(),{})
        self.assertEqual(len(self.rows(self.effect)),1)
        self.assertEqual(self.charges(self.effect),[("tenant","signed-op",2)])
        self.assertEqual(self.charges(self.control),self.charges(self.effect))
        rows=self.persisted()
        self.assertEqual(len(rows),1)
        tenant,op,grant,receipt,cost=rows[0]
        proof=good["outcome"]["commitment"]
        self.assertEqual((tenant,op,cost),("tenant","signed-op",2))
        self.assertEqual(grant["payload"],grant_for(self.authority,request))
        self.assertEqual(receipt,proof["receipt"])
        self.assertEqual(self.persisted_observations()[(tenant,op)],proof["coordinator_observation"])
        self.assertEqual(verify_commitment(self.authority,request,content,proof,2),proof)
        if path:=os.environ.get("PF_SIGNED_PROFILE_REPORT"):
            Path(path).write_bytes(canonical({"contract":"pf-signed-profile-observation-v1",
                "source":os.environ["PF_OBSERVATION_SOURCE"],"run":os.environ["PF_OBSERVATION_RUN"],
                "authority":self.authority,"approval":self.approval,"approval_producer":self.approval_producer,"request":request,
                "observed_mask":observed["document"],"content_sha256":hashlib.sha256(content).hexdigest(),
                "ledger":{"grant":grant,"receipt":receipt,"cost":cost},
                "committed":good,"replay":again,"wrong_peer":bad}))
        print("PASS: independent signed profile, actual workload transport, grant bypass refusal, verified commitment and historical replay")
        print("APPROVAL PRODUCER:",self.approval_producer["kind"])
