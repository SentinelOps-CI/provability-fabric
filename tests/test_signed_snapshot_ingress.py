# SPDX-License-Identifier: Apache-2.0
"""Separate signed-profile native qualification using actual transport and read."""
import base64
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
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

    def broker_approval(self, binary, broker_binary, scope):
        """Run separate real issuer and broker processes; return the exact export."""
        issuer_uid, broker_uid = 65520, 65521
        self.assertEqual(os.geteuid(),0)
        self.assertNotEqual(issuer_uid,broker_uid)
        issuer_dir=self.root/"approval-issuer"
        broker_dir=self.root/"approval-broker"
        sock_dir=self.root/"approval-socket"
        for directory,uid in ((issuer_dir,issuer_uid),(broker_dir,broker_uid)):
            directory.mkdir(mode=0o700)
            os.chown(directory,uid,uid)
        sock_dir.mkdir(mode=0o750)
        os.chown(sock_dir,issuer_uid,broker_uid)
        sock_dir.chmod(0o2750)
        sock=sock_dir/"approval.sock"
        public=issuer_dir/"public.json"
        host_binary=os.environ.get("PF_SNAPSHOT_ISSUER_HOST_BINARY")
        producer=self.root/("approval-issuer-bin" if host_binary else "approval-kernel.test")
        broker=self.root/"approval-broker-bin"
        for original,destination in ((Path(host_binary) if host_binary else binary,producer),(broker_binary,broker)):
            self.assertTrue(original.is_absolute() and original.is_file())
            shutil.copyfile(original,destination)
            destination.chmod(0o555)
        identity="d"*64
        store=broker_dir/"store"
        store.mkdir(mode=0o700)
        os.chown(store,broker_uid,broker_uid)
        for name,data in (("identity",(identity+"\n").encode()),("writer.lock",b"")):
            path=store/name
            path.write_bytes(data)
            path.chmod(0o600)
            os.chown(path,broker_uid,broker_uid)
        fd=os.open(store,os.O_RDONLY|os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
        env={"PATH":"/usr/bin:/bin","PF_SNAPSHOT_APPROVAL_INPUT":json.dumps(scope,separators=(",",":")),
             "PF_SNAPSHOT_ISSUER_SOCKET":str(sock),"PF_SNAPSHOT_BROKER_UID":str(broker_uid),
             "PF_SNAPSHOT_ISSUER_PUBLIC":str(public)}
        host_meta=None
        if host_binary:
            # The test producer provides plan bytes only; the supervisor
            # provisions a separate private key and root-owned policy files.
            provision=subprocess.run([str(binary),"-test.run","^TestBoundApprovalSnapshotProvisioning$","-test.v"],
                env=env,capture_output=True,check=True,timeout=30,text=True)
            prefix="PF_SNAPSHOT_PROVISIONING="
            records=[line[len(prefix):] for line in provision.stdout.splitlines() if line.startswith(prefix)]
            self.assertEqual(len(records),1)
            self.assertIn("--- PASS: TestBoundApprovalSnapshotProvisioning",provision.stdout)
            inputs=json.loads(records[0])
            self.assertEqual(set(inputs),{"policy","plan"})
            raw_plan=base64.urlsafe_b64decode(inputs["plan"]+"="*((-len(inputs["plan"]))%4))
            self.assertEqual(hashlib.sha256(raw_plan).hexdigest(),inputs["policy"]["PlanSHA256"])
            key=issuer_dir/"signer.pem"
            subprocess.run(["openssl","genpkey","-algorithm","ED25519","-out",str(key)],
                           check=True,capture_output=True,timeout=10)
            key.chmod(0o600)
            os.chown(key,issuer_uid,issuer_uid)
            host_meta={"public":public_key(key)[-32:].hex(),"plan":inputs["plan"]}
            provision_dir=self.root/"approval-provision"
            provision_dir.mkdir(mode=0o750)
            os.chown(provision_dir,0,issuer_uid)
            provision_dir.chmod(0o750)
            trusted_plan=provision_dir/"plan.json"
            config=provision_dir/"config.json"
            trusted_plan.write_bytes(raw_plan)
            settings={"policy":inputs["policy"],"plan_file":str(trusted_plan),"key_file":str(key),
                      "public_hex":host_meta["public"],"socket":str(sock),"broker_uid":broker_uid}
            def configure(value):
                config.write_text(json.dumps(value,separators=(",",":"),ensure_ascii=True))
                os.chown(config,0,issuer_uid)
                config.chmod(0o640)
            os.chown(trusted_plan,0,issuer_uid)
            trusted_plan.chmod(0o640)
            def refused():
                result=subprocess.run([str(producer),str(config)],cwd=self.root,env={"PATH":"/usr/bin:/bin"},
                    user=issuer_uid,group=issuer_uid,extra_groups=[],umask=0o077,
                    capture_output=True,text=True,timeout=10)
                self.assertNotEqual(result.returncode,0)
                self.assertEqual(result.stderr.strip(),"bound issuer did not complete")
                self.assertFalse(sock.exists())
            configure(settings|{"public_hex":"0"*64})
            refused()
            configure(settings)
            key.chmod(0o640)
            refused()
            key.chmod(0o600)
            command=[str(producer),str(config)]
            producer_env={"PATH":"/usr/bin:/bin"}
        else:
            command=[str(producer),"-test.run","^TestBoundApprovalSnapshotService$","-test.v"]
            producer_env=env
        proc=subprocess.Popen(command,cwd=self.root,env=producer_env,
            user=issuer_uid,group=issuer_uid,extra_groups=[],umask=0o077,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        try:
            for _ in range(200):
                self.assertIsNone(proc.poll(),"issuer terminated before readiness")
                if host_meta is not None and sock.is_socket() and stat.S_IMODE(sock.stat().st_mode)==0o660:
                    meta=host_meta
                    break
                if host_meta is None and public.is_file() and sock.is_socket():
                    try:
                        meta=json.loads(public.read_bytes())
                    except json.JSONDecodeError:
                        time.sleep(0.05)
                        continue
                    break
                time.sleep(0.05)
            else:
                self.fail("issuer readiness timeout")
            self.assertEqual(set(meta),{"public","plan"})
            socket_stat=sock.stat()
            self.assertEqual((socket_stat.st_uid,socket_stat.st_gid),(issuer_uid,broker_uid))
            self.assertEqual(stat.S_IMODE(socket_stat.st_mode),0o660)
            plan=base64.urlsafe_b64decode(meta["plan"]+"="*((-len(meta["plan"]))%4))
            plan_path=broker_dir/"plan.json"
            plan_path.write_bytes(plan)
            plan_path.chmod(0o600)
            os.chown(plan_path,broker_uid,broker_uid)
            output=broker_dir/"approval.json"
            broker_env={"PATH":"/usr/bin:/bin","PF_KERNEL_APPROVAL_SOCKET":str(sock),
                "PF_KERNEL_APPROVAL_UID":str(issuer_uid),"PF_KERNEL_APPROVAL_PUBLIC_HEX":meta["public"],
                "PF_KERNEL_APPROVAL_DEPLOYMENT":scope["deployment"],
                "PF_KERNEL_APPROVAL_POLICY_SHA256":scope["policy_sha256"],
                "PF_KERNEL_APPROVAL_TENANT":scope["tenant"],"PF_KERNEL_APPROVAL_SUBJECT":scope["subject"],
                "PF_BROKER_RESERVATION_DIR":str(store),"PF_BROKER_RESERVATION_ID":identity,
                "PF_BROKER_PLAN_FILE":str(plan_path),"PF_BROKER_APPROVAL_OUT":str(output)}
            def run_broker():
                return subprocess.run([str(broker)],cwd=self.root,env=broker_env,user=broker_uid,
                    group=broker_uid,extra_groups=[],umask=0o077,capture_output=True,text=True,timeout=20)
            result=run_broker()
            self.assertEqual(result.returncode,0,result.stderr)
            self.assertIn("approval verified; effect_status=not_executed",result.stdout)
            logs,_=proc.communicate(timeout=10)
            self.assertEqual(proc.returncode,0,logs)
            if not host_binary:
                self.assertIn("--- PASS: TestBoundApprovalSnapshotService",logs)
            raw=output.read_bytes()
            self.assertLessEqual(len(raw),8192)
            self.assertEqual(stat.S_IMODE(output.stat().st_mode),0o600)
            self.assertEqual(output.stat().st_uid,broker_uid)
            package=json.loads(raw)
            self.assertEqual(set(package),{"public","plan","envelope"})
            self.assertEqual(package["public"],meta["public"])
            self.assertEqual(package["plan"],meta["plan"])
            tombstones=[entry for entry in store.iterdir() if entry.name not in ("identity","writer.lock")]
            expected=hashlib.sha256(b"signed-plan").hexdigest()
            self.assertEqual([entry.name for entry in tombstones],[expected])
            self.assertEqual(tombstones[0].read_text(),"pf-broker-reservation-v1 "+hashlib.sha256(plan).hexdigest()+"\n")
            replay=run_broker()
            self.assertNotEqual(replay.returncode,0)
            self.assertIn("plan ID consumed or reservation unavailable",replay.stderr)
            self.assertEqual(output.read_bytes(),raw)
            self.approval_producer={"kind":"provisioned-go-issuer-rust-broker" if host_binary else "actual-go-rust-broker","issuer_uid":issuer_uid,
                "broker_uid":broker_uid,"binary_sha256":hashlib.sha256(producer.read_bytes()).hexdigest(),
                "broker_sha256":hashlib.sha256(broker.read_bytes()).hexdigest(),
                "export_sha256":hashlib.sha256(raw).hexdigest(),"export_bytes":b64(raw),
                "reservation_sha256":hashlib.sha256(tombstones[0].read_bytes()).hexdigest(),
                "plan_sha256":hashlib.sha256(plan).hexdigest(),"restart_replay_refused":True}
            if host_binary:
                self.approval_producer["provisioning_refusals"]=["wrong_public_pin","unsafe_key_mode"]
            return package
        finally:
            if proc.poll() is None:
                proc.kill()
            proc.communicate(timeout=10)

    def additional_authority(self):
        result=super().additional_authority()
        # The real Go producer uses the same independently provisioned
        # fixture scope and a fresh in-memory key. The original OpenSSL
        # fixture remains a separate qualification, not a fallback.
        self.approval_producer={"kind":"openssl-disposable-fixture"}
        if os.environ.get("PF_SNAPSHOT_ISSUER_HOST_BINARY") and not (os.environ.get("PF_SNAPSHOT_GO_APPROVAL_BINARY") and os.environ.get("PF_SNAPSHOT_BROKER_BINARY")):
            self.fail("provisioned issuer requires plan generator and broker")
        if binary:=os.environ.get("PF_SNAPSHOT_GO_APPROVAL_BINARY"):
            scope={"deployment":"snapshot-isolation","policy_sha256":digest(self.policy),
                   "tenant":"tenant","subject":"alice","resource":"document",
                   "sha256":self.sha,"operation":"signed-op"}
            path=Path(binary)
            self.assertTrue(path.is_absolute() and path.is_file())
            if broker_binary:=os.environ.get("PF_SNAPSHOT_BROKER_BINARY"):
                self.approval=self.broker_approval(path,Path(broker_binary),scope)
                return result|{"kernel_approval_digest":digest(self.approval)}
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
        if os.environ.get("PF_SNAPSHOT_BROKER_BINARY"):
            self.fail("broker qualification requires actual Go issuer binary")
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
        wrong_peer_masks=observer.drain()
        self.assertEqual(wrong_peer_masks,{})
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
        replay_masks=observer.drain()
        self.assertEqual(replay_masks,{})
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
                "attempt":os.environ["PF_OBSERVATION_ATTEMPT"],
                "allowed":self.allowed,"policy":self.policy,"monitor_config":self.config,
                "row_counts":{"coordinator":len(self.rows(self.control)),"actuator":len(self.rows(self.effect)),"ledger":len(rows)},
                "charges":self.charges(self.effect),"wrong_peer_masks":wrong_peer_masks,"replay_masks":replay_masks,
                "authority":self.authority,"approval":self.approval,"approval_producer":self.approval_producer,"request":request,
                "observed_mask":observed["document"],"content_sha256":hashlib.sha256(content).hexdigest(),
                "ledger":{"grant":grant,"receipt":receipt,"cost":cost},
                "committed":good,"replay":again,"wrong_peer":bad}))
        print("PASS: independent signed profile, actual workload transport, grant bypass refusal, verified commitment and historical replay")
        print("APPROVAL PRODUCER:",self.approval_producer["kind"])
