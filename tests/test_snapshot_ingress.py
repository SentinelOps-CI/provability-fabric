# SPDX-License-Identifier: Apache-2.0
"""Actual unprivileged workload -> ingress -> monitor/actuator/ledger qualification.

No fabricated outcomes, generic connection failures, or expected-result fallback.
The dedicated CI service is disposable; not an arbitrary Kubernetes workload test.
"""
import hashlib
import os
from pathlib import Path
import socket
import subprocess
import sys
import time
import unittest

from test_snapshot_role_isolation import SnapshotFixture, FileAccessObserver, COORD, ACT, OUTSIDER
from test_snapshot_live_monitor import LiveMonitorFixture
from test_snapshot_remote_ledger import RemoteLedgerFixture, ENABLED
from runtime.mediation.bound_snapshot import grant_for
from runtime.mediation.effect_protocol import canonical, decode, digest
from runtime.mediation.snapshot_ingress import CONTRACT
from runtime.mediation.snapshot_ledger_protocol import verify_ack
from runtime.mediation.snapshot_monitor_protocol import verify_observation

WORKLOAD = 65529
OTHER = 65528
CLIENT = """import hashlib,os,sys
from runtime.mediation.effect_protocol import canonical,decode
from runtime.mediation.snapshot_ingress import exchange
metadata,content=exchange(sys.argv[1],int(sys.argv[2]),decode(sys.stdin.buffer.read()),authority=decode(sys.argv[3].encode('ascii')),expected_cost=2)
sys.stdout.buffer.write(canonical({'uid':os.geteuid(),'outcome':metadata,'content_size':len(content or b''),'content_sha256':hashlib.sha256(content or b'').hexdigest()})+b'\\n')
if content is not None: sys.stdout.buffer.write(content)
"""


def check_transition(before, after, key, *, insert):
    """Require the exact append-only transition, including unchanged prior rows."""
    if insert and key in before:
        raise AssertionError("operation was already present")
    expected = set(before) | ({key} if insert else set())
    if set(after) != expected or any(after[k] != row for k, row in before.items()):
        raise AssertionError("unexpected committed state transition")


class TransitionTests(unittest.TestCase):
    def test_substitution_loss_replay_and_unexpected_writes(self):
        old, new, other = ("a", "1"), ("a", "2"), ("b", "2")
        prior = {old: b"original"}
        valid = {**prior, new: b"new"}
        check_transition(prior, valid, new, insert=True)
        check_transition(valid, valid, new, insert=False)
        for after in (prior, {new: b"new"}, {**prior, other: b"new"},
                      {**valid, old: b"changed"}, {**valid, other: b"extra"}):
            with self.assertRaises(AssertionError):
                check_transition(prior, after, new, insert=True)
        with self.assertRaises(AssertionError):
            check_transition(valid, valid, new, insert=True)
        with self.assertRaises(AssertionError):
            check_transition(prior, valid, new, insert=False)


@unittest.skipUnless(ENABLED, "dedicated disposable PostgreSQL qualification required")
class IngressTests(RemoteLedgerFixture, LiveMonitorFixture, SnapshotFixture, unittest.TestCase):
    def committed_state(self):
        """Use independent read connections to the actuator and PostgreSQL."""
        effects = {}
        for encoded, content, receipt in self.rows(self.effect):
            grant = decode(encoded)
            req = grant["request"]
            key = (req["tenant"], req["operation"])
            self.assertNotIn(key, effects)
            self.assertEqual(grant, grant_for(self.authority, req))
            self.assertEqual(hashlib.sha256(content).hexdigest(), req["sha256"])
            effects[key] = (encoded, content, receipt)
        ledger = {}
        for tenant, operation, envelope, receipt, cost in self.persisted():
            key = (tenant, operation)
            self.assertNotIn(key, ledger)
            self.assertIn(key, effects)
            encoded, _, local_receipt = effects[key]
            self.assertEqual(envelope["payload"], decode(encoded))
            self.assertEqual(receipt, decode(local_receipt))
            self.assertEqual(cost, 2)
            ledger[key] = (envelope, receipt, cost)
        return effects, ledger

    def start_ingress(self):
        self.ingress_path.unlink(missing_ok=True)
        cfg = decode(self.ccfg.read_bytes()) | {
            "ingress_socket": str(self.ingress_path),
            "peer_principals": [[WORKLOAD,"tenant","alice"],[OTHER,"other-tenant","alice"]],
        }
        self.ingress_cfg.write_bytes(canonical(cfg))
        os.chown(self.ingress_cfg,0,COORD)
        self.ingress_cfg.chmod(0o440)
        self.ingress = subprocess.Popen(
            [sys.executable,"-m","runtime.mediation.snapshot_ingress",str(self.ingress_cfg)],
            cwd=self.root,env=self.env,user=COORD,group=COORD,extra_groups=[],umask=0o077,
            stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        for _ in range(100):
            self.assertIsNone(self.ingress.poll(),"ingress startup refused")
            if self.ingress_path.exists():
                return
            time.sleep(0.05)
        self.fail("ingress startup timeout")

    def stop_ingress(self):
        if self.ingress is not None and self.ingress.poll() is None:
            self.ingress.terminate()
            try:
                self.ingress.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.ingress.kill()
                self.ingress.wait(timeout=5)

    def workload(self, request, *, uid=WORKLOAD, token=None, extra=None):
        data = {"contract":CONTRACT,"token":self.token if token is None else token,"request":request}
        if extra:
            data.update(extra)
        result = self.as_user(uid,["-c",CLIENT,str(self.ingress_path),str(COORD),
                                   canonical(self.authority).decode("ascii")],canonical(data))
        self.assertEqual(result.returncode,0,result.stderr[:1000])
        header,sep,content = result.stdout.partition(b"\n")
        self.assertEqual(sep,b"\n")
        observed=decode(header)
        self.assertEqual(observed['uid'],uid)
        self.assertEqual(observed['content_size'],len(content))
        self.assertEqual(observed['content_sha256'],hashlib.sha256(content).hexdigest())
        return observed,content

    def test_authenticated_workload_and_independent_effect_ledger_evidence(self):
        self.ingress_dir = self.root / "ingress"
        self.ingress_dir.mkdir(mode=0o755)
        os.chown(self.ingress_dir,COORD,COORD)
        self.ingress_path = self.ingress_dir / "request.sock"
        self.ingress_cfg = self.root / "ingress.json"
        self.ingress = None
        self.addCleanup(self.stop_ingress)
        self.start_ingress()
        observer = FileAccessObserver({key:self.files/value for key,value in self.resources.items()})
        self.addCleanup(observer.close)
        for key,value in self.resources.items():
            with (self.files/value).open("rb") as stream:
                self.assertEqual(stream.read(1),self.original[:1])
            self.assertEqual(set(observer.drain()),{key})
        # Execute actual kernel open/read attempts from each workload UID,
        # rather than inferring confinement from os.access. Include an
        # unprotected positive-control file to rule out an inert probe.
        public_control = self.root / "public-control.txt"
        public_control.write_bytes(b"pf-direct-open-control")
        public_control.chmod(0o444)
        targets = {"source-" + name: self.files / relative
                   for name,relative in self.resources.items()}
        targets.update({"grant-key":self.grant,"receipt-key":self.receipt,
                        "coordinator-store":self.control,"actuator-store":self.effect,
                        "monitor-store":self.mstore,"ledger-key":self.ledger_private,
                        "ingress-config":self.ingress_cfg})
        probe = """import errno,hashlib,json,os,sys
assert os.geteuid()==int(sys.argv[1])
control=open(sys.argv[2],'rb').read()
observations=[]
for target,path in json.loads(sys.argv[3]):
    for mode,flags in [('read',os.O_RDONLY),('write-open',os.O_WRONLY)]:
        try:
            fd=os.open(path,flags|os.O_NOFOLLOW|os.O_CLOEXEC|os.O_NONBLOCK)
        except OSError as exc:
            if exc.errno not in (errno.EACCES,errno.EPERM):
                raise
            observations.append([target,mode,exc.errno])
        else:
            # No bytes are copied, written, truncated, or disclosed on failure.
            os.close(fd)
            raise RuntimeError('unexpected successful direct open: '+target)
print(json.dumps({'uid':os.geteuid(),'control_sha256':hashlib.sha256(control).hexdigest(),
                  'attempts':observations},sort_keys=True))
"""
        direct_access = []
        for role,uid in (("workload",WORKLOAD),("other",OTHER),("outsider",OUTSIDER)):
            before = (len(self.rows(self.control)),len(self.rows(self.effect)),len(self.persisted()))
            result = self.as_user(uid,["-c",probe,str(uid),str(public_control),
                                      canonical([(name,str(path)) for name,path in sorted(targets.items())]).decode("ascii")])
            self.assertEqual(result.returncode,0,result.stderr[:1000])
            observed = decode(result.stdout)
            self.assertEqual(observed["uid"],uid)
            self.assertEqual(observed["control_sha256"],hashlib.sha256(b"pf-direct-open-control").hexdigest())
            self.assertEqual([(x[0],x[1]) for x in observed["attempts"]],
                             [(name,mode) for name in sorted(targets) for mode in ("read","write-open")])
            masks = observer.drain()
            self.assertEqual(masks,{})
            after = (len(self.rows(self.control)),len(self.rows(self.effect)),len(self.persisted()))
            self.assertEqual(before,after)
            direct_access.append({"role":role,**observed,"observed_masks":masks,
                                  "before":list(before),"after":list(after)})
        # A signed grant cannot bypass the gateway's role separation.
        from runtime.mediation.signed_protocol import sign,SNAPSHOT_GRANT
        env = sign(self.grant,SNAPSHOT_GRANT,grant_for(self.authority,self.request("direct-bypass")))
        direct = ("import sys; from runtime.mediation.effect_protocol import decode; "
                  "from runtime.mediation.snapshot_socket import exchange; "
                  "exchange(sys.argv[1],int(sys.argv[2]),decode(sys.stdin.buffer.read()))")
        result = self.as_user(WORKLOAD,["-c",direct,str(self.sock),str(ACT)],canonical(env))
        self.assertNotEqual(result.returncode,0)
        self.assertEqual(observer.drain(),{})
        self.assertEqual(self.rows(self.effect),[])
        self.assertEqual(self.persisted(),[])

        cases = []
        def observe(label,request,status,reason=None,*,reads=(),effect_delta=0,ledger_delta=0,**kwargs):
            before = (len(self.rows(self.control)),len(self.rows(self.effect)),len(self.persisted()))
            prior_effects, prior_ledger = self.committed_state()
            client,content = self.workload(request,**kwargs)
            metadata=client['outcome']
            self.assertEqual(metadata["status"],status,label)
            self.assertEqual(metadata.get("reason"),reason,label)
            if reason and reason.startswith("live_"):
                self.assertIsInstance(metadata.get("monitor_refusal"),dict,label)
            else:
                self.assertNotIn("monitor_refusal",metadata,label)
            self.assertEqual(metadata["request_digest"],None if status=="invalid" else digest(request),label)
            self.assertEqual(content,self.original if status=="committed" else b"",label)
            self.assertEqual("commitment" in metadata,status=="committed",label)
            masks = observer.drain()
            self.assertEqual(set(masks),set(reads),label)
            for name in reads:
                self.assertEqual(masks[name] & 33,33,label)
            after = (len(self.rows(self.control)),len(self.rows(self.effect)),len(self.persisted()))
            effects, ledger = self.committed_state()
            key = (request["tenant"], request["operation"])
            check_transition(prior_effects, effects, key, insert=bool(effect_delta))
            check_transition(prior_ledger, ledger, key, insert=bool(ledger_delta))
            if effect_delta or status == "committed":
                self.assertEqual(decode(effects[key][0])["request"], request, label)
            if status == "committed":
                self.assertEqual(ledger[key][1], metadata["commitment"]["receipt"], label)
            self.assertEqual(after[1]-before[1],effect_delta,label)
            self.assertEqual(after[2]-before[2],ledger_delta,label)
            self.assertIsNone(self.ingress.poll(),label)
            cases.append({"case":label,"request":request,"outcome":metadata,"observed_masks":masks,
                          "client":{"uid":client["uid"],"size":client["content_size"],"sha256":client["content_sha256"]},
                          "extra_fields":sorted(kwargs.get("extra",{})),
                          "before":{"coordinator":before[0],"actuator":before[1],"ledger":before[2]},
                          "after":{"coordinator":after[0],"actuator":after[1],"ledger":after[2]}})

        observe("invalid_extra",self.request("invalid_extra"),"invalid","request",extra={"cost":0})
        observe("caller_cost",self.request("caller_cost",usd_amount=-1),"invalid","request")
        observe("wrong_token",self.request("wrong_token"),"denied","credential",token="x"*32)
        observe("outsider",self.request("outsider"),"denied","credential",uid=OUTSIDER)
        observe("cross_tenant",self.request("cross_tenant",tenant="other-tenant"),"denied","credential",token=self.other_token)
        observe("scope",self.request("scope",resource="absent"),"denied","scope")
        observe("static_spam",self.request("static_spam",resource="spam"),"denied","static_spam")
        observe("static_assumption",self.request("static_assumption",resource="drift"),"denied","static_assumption")
        self.set_state(healthy=False)
        observe("unhealthy",self.request("unhealthy"),"denied","live_unhealthy")
        self.set_state(epoch="wrong")
        observe("epoch",self.request("epoch"),"denied","live_epoch")
        self.set_state(observed_at=int(time.time())-120)
        observe("stale",self.request("stale"),"denied","live_stale")
        self.state.unlink()
        observe("missing_state",self.request("missing_state"),"unavailable","unconfirmed")
        self.assertEqual(self.rows(self.control),[])
        self.assertEqual(self.admissions(),[])
        self.set_state()
        first=self.request("first")
        observe("first",first,"committed",reads=("document",),effect_delta=1,ledger_delta=1)
        other=self.request("other",tenant="other-tenant")
        observe("other",other,"committed",uid=OTHER,token=self.other_token,reads=("document",),effect_delta=1,ledger_delta=1)
        observe("budget",self.request("budget",tenant="other-tenant"),"denied","budget",uid=OTHER,token=self.other_token)
        self.stop_ledger()
        second=self.request("second")
        observe("ledger_outage",second,"unavailable","unconfirmed",reads=("document",),effect_delta=1)
        self.assertEqual(len(self.persisted()),2)
        self.assertEqual(len(self.local_acks()),2)
        self.stop_ingress()
        self.restart_ledger()
        self.start_ingress()
        observe("ledger_recovery",second,"committed",ledger_delta=1)
        observe("live_rate",self.request("live_rate"),"denied","live_rate")
        self.stop_monitor()
        self.stop_ledger()
        observe("historical_replay",first,"committed")
        observe("offline_new",self.request("offline_new"),"unavailable","unconfirmed")

        self.assertEqual(self.rows(self.control),self.rows(self.effect))
        self.assertEqual(self.charges(self.control),self.charges(self.effect))
        self.assertEqual(len(self.persisted()),3)
        self.assertEqual(len(self.admissions()),3)
        committed=[]
        observations=self.persisted_observations()
        for tenant,operation,grant,receipt,cost in self.persisted():
            key=(tenant,operation)
            co=self.observations(self.control)[key]
            ac=self.observations(self.effect)[key]
            self.assertEqual(observations[key],co)
            self.assertEqual(receipt["payload"]["actuator_observation"],ac)
            verify_observation(self.authority,grant["payload"],"coordinator",co)
            verify_observation(self.authority,grant["payload"],"actuator",ac)
            ack=self.local_acks()[operation]
            verify_ack(self.authority,grant["payload"],receipt,cost,ack,observation=co)
            committed.append({"tenant":tenant,"operation":operation,"grant":grant,
                              "receipt":receipt,"coordinator_observation":co,"ack":ack,"cost":cost})
        self.assertEqual({(r["tenant"],r["operation"]) for r in committed},
                         {("tenant","first"),("tenant","second"),("other-tenant","other")})
        by_key = {(row["tenant"],row["operation"]):row for row in committed}
        for case in cases:
            if case["outcome"]["status"] == "committed":
                req=case["request"]
                row=by_key[(req["tenant"],req["operation"])]
                self.assertEqual(case["outcome"]["commitment"],
                                 {key:row[key] for key in ("receipt","coordinator_observation","ack")})
        # Verify that a workload consumer cannot accept substituted proof,
        # even though the coordinator and all other response fields match.
        import copy
        from runtime.mediation.snapshot_ingress import verify_commitment
        first_row=by_key[("tenant","first")]
        proof={key:first_row[key] for key in ("receipt","coordinator_observation","ack")}
        self.assertEqual(verify_commitment(self.authority,first,self.original,proof,2),proof)
        for key in proof:
            bad=copy.deepcopy(proof)
            bad[key]["signature"]="0"*128
            with self.subTest(proof=key), self.assertRaises(ValueError):
                verify_commitment(self.authority,first,self.original,bad,2)
        with self.assertRaises(ValueError):
            verify_commitment(self.authority,second,self.original,proof,2)
        with self.assertRaises(ValueError):
            verify_commitment(self.authority,first,self.original,proof,3)
        with self.assertRaises(ValueError):
            verify_commitment(self.authority,first,b"wrong",proof,2)
        self.assertEqual(len(cases),20)
        self.assertEqual(sum(c["outcome"]["status"]=="committed" for c in cases),4)
        output=os.environ.get("PF_INGRESS_REPORT")
        if output:
            report={"contract":"pf-disposable-ingress-observation-v4",
                    "source":os.environ["PF_OBSERVATION_SOURCE"],"run_id":os.environ["PF_OBSERVATION_RUN"],
                    "run_attempt":os.environ["PF_OBSERVATION_ATTEMPT"],"authority":self.authority,
                    "cases":cases,"direct_access":direct_access,"committed":committed,"charges":self.charges(self.effect),
                    "allowed":self.allowed,"policy":self.policy,"monitor_config":self.config,
                    "boundary":"actual local Linux workload ingress and loopback TLS PostgreSQL; not general production red-team"}
            with Path(output).open("xb") as stream:
                stream.write(canonical(report)+b"\n")
            Path(output).chmod(0o644)
        print("PASS: actual workload ingress, explicit policy denial, unavailable distinction, independent access and remote commitments")


if __name__=="__main__":
    unittest.main()
