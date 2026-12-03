# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from datetime import timedelta
import json
import subprocess
import unittest
from unittest.mock import patch
import test_release_artifact_provenance as fixture
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_archive_contents import MemberPolicy, VerifiedMember
from tools.ci.release_qualification import digest
from tools.ci.release_source_binding import SourcePolicy
from tools.ci.release_qualification_observation import DOMAIN, QualificationPlan, plan_binding, witness_bindings, adjudicate, adjudicate_source_bound

NOW=fixture.NOW

class CollectorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.signer=fixture.ProvenanceTests()
        fixture.ProvenanceTests.setUpClass()
        cls.addClassCleanup(fixture.ProvenanceTests.doClassCleanups)
        key=subprocess.check_output(["openssl","pkey","-in",str(cls.signer.root/"other"),"-pubout","-outform","DER"])[-32:]
        cls.plan=QualificationPlan("rust-libtest","collector",key,"d"*40,"e"*64,"f"*64,(("tests",("module::a",)),))
        cls.pin=plan_binding(cls.signer.policy,cls.plan)
        cls.provenance=replace(cls.signer.policy,policy_sha256=cls.pin)

    def evidence(self, bad=False):
        execution=json.dumps({"contract":"pf-release-qualification-execution-v1","kind":self.plan.kind,
                              "source_commit":"a"*40,"source_tree":self.plan.source_tree,
                              "workflow_sha256":self.plan.workflow_sha256,"toolchain_sha256":self.plan.toolchain_sha256,
                              "exits":{"execution":0}}).encode()
        log=b"running 1 test\ntest module::a ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n"
        if bad: log=log.replace(b"module::a",b"module::b")
        records=tuple(VerifiedMember(name,data,digest(data)) for name,data in (("execution.json",execution),("execution.log",log)))
        members=tuple(MemberPolicy(r.name,len(r.data),r.sha256) for r in records)
        return records,members

    def invoke(self,bad=False,changes=None,key="other"):
        records,members=self.evidence(bad)
        payload=witness_bindings(self.provenance,self.plan,members,self.pin)|{
            "started_at":(NOW-timedelta(minutes=2)).isoformat(),
            "completed_at":(NOW-timedelta(minutes=1)).isoformat(),"issued_at":NOW.isoformat()}
        raw=json.dumps(payload|(changes or {})).encode()
        sig=self.signer.sign(raw,key=key,domain=DOMAIN)
        with patch("tools.ci.release_qualification_observation.retrieve_verified_contents",return_value=records) as get:
            try:
                return adjudicate(self.provenance,self.plan,members,self.pin,b"producer",b"signature",raw,sig,"fixture",now=NOW)
            finally:
                self.called=get.called

    def test_signed_exact_evidence_and_semantics(self):
        self.assertEqual(self.invoke()["result"]["test_count"],1)
        with self.assertRaises(EvidenceError): self.invoke(bad=True)
        self.assertTrue(self.called)

    def test_go_collector_semantic_composition(self):
        plan=replace(self.plan,kind="go-test-json",expected=(("example/go",("TestOne",)),))
        pin=plan_binding(self.signer.policy,plan)
        provenance=replace(self.signer.policy,policy_sha256=pin)
        execution=json.dumps({"contract":"pf-release-qualification-execution-v1","kind":plan.kind,
            "source_commit":provenance.run.commit,"source_tree":plan.source_tree,
            "workflow_sha256":plan.workflow_sha256,"toolchain_sha256":plan.toolchain_sha256,
            "exits":{"execution":0}}).encode()
        def run(terminal, stamp=NOW-timedelta(seconds=90)):
            events=[("start",{}),("run",{"Test":"TestOne"}),(terminal,{"Test":"TestOne"}),("pass",{})]
            log=b"".join(json.dumps({"Time":stamp.isoformat(),"Package":"example/go",
                "Action":action,**fields}).encode()+b"\n" for action,fields in events)
            records=tuple(VerifiedMember(name,data,digest(data)) for name,data in
                          (("execution.json",execution),("execution.log",log)))
            members=tuple(MemberPolicy(r.name,len(r.data),r.sha256) for r in records)
            raw=json.dumps(witness_bindings(provenance,plan,members,pin)|{
                "started_at":(NOW-timedelta(minutes=2)).isoformat(),
                "completed_at":(NOW-timedelta(minutes=1)).isoformat(),"issued_at":NOW.isoformat()}).encode()
            sig=self.signer.sign(raw,key="other",domain=DOMAIN)
            with patch("tools.ci.release_qualification_observation.retrieve_verified_contents",return_value=records):
                return adjudicate(provenance,plan,members,pin,b"producer",b"sig",raw,sig,"fixture",now=NOW)
        self.assertEqual(run("pass")["result"]["test_count"],1)
        with self.assertRaises(EvidenceError): run("skip")
        for stamp in (NOW-timedelta(days=1), NOW+timedelta(seconds=1)):
            with self.subTest(stamp=stamp), self.assertRaises(EvidenceError):
                run("pass", stamp)

    def test_artifact_population_is_independently_pinned(self):
        content=b"disposable binary bytes"
        name="deliverables/pf"
        plan=replace(self.plan,kind="release-artifacts",expected=((name,(len(content),digest(content))),))
        pin=plan_binding(self.signer.policy,plan)
        provenance=replace(self.signer.policy,policy_sha256=pin)
        execution=json.dumps({"contract":"pf-release-qualification-execution-v1","kind":plan.kind,
            "source_commit":provenance.run.commit,"source_tree":plan.source_tree,
            "workflow_sha256":plan.workflow_sha256,"toolchain_sha256":plan.toolchain_sha256,
            "exits":{"execution":0}}).encode()
        records=tuple(VerifiedMember(n,b,digest(b)) for n,b in (("execution.json",execution),(name,content)))
        members=tuple(MemberPolicy(r.name,len(r.data),r.sha256) for r in records)
        raw=json.dumps(witness_bindings(provenance,plan,members,pin)|{
            "started_at":(NOW-timedelta(minutes=2)).isoformat(),
            "completed_at":(NOW-timedelta(minutes=1)).isoformat(),"issued_at":NOW.isoformat()}).encode()
        sig=self.signer.sign(raw,key="other",domain=DOMAIN)
        with patch("tools.ci.release_qualification_observation.retrieve_verified_contents",return_value=records):
            result=adjudicate(provenance,plan,members,pin,b"producer",b"sig",raw,sig,"fixture",now=NOW)
            self.assertEqual(result["result"]["deliverables"],[{"name":name,"size":len(content),"sha256":digest(content)}])
        for altered in (members[:1],members+(MemberPolicy("deliverables/extra",1,"a"*64),),
                        (members[0],replace(members[1],sha256="a"*64))):
            with self.assertRaises(EvidenceError):
                witness_bindings(provenance,plan,altered,pin)
        with self.assertRaises(EvidenceError):
            plan_binding(provenance,replace(plan,expected=(("execution.json",(1,"a"*64)),)))

    def test_wrong_authority_or_checkout_never_retrieves(self):
        for changes,key in (({"checkout_tree":"0"*40},"other"),({"members_sha256":"0"*64},"other"),
                            ({"started_at":(NOW-timedelta(days=2)).isoformat()},"other"),(None,"trusted")):
            with self.subTest(changes=changes,key=key):
                with self.assertRaises(EvidenceError): self.invoke(changes=changes,key=key)
                self.assertFalse(self.called)

    def test_independent_static_plan(self):
        _,members=self.evidence()
        with self.assertRaises(EvidenceError): witness_bindings(self.provenance,self.plan,members,"0"*64)
        with self.assertRaises(EvidenceError): witness_bindings(self.provenance,replace(self.plan,collector_public_key=self.provenance.producer_public_key),members,self.pin)


    def test_source_bound_composition_and_drift(self):
        records,members=self.evidence()
        raw=json.dumps(witness_bindings(self.provenance,self.plan,members,self.pin)|{
            "started_at":(NOW-timedelta(minutes=2)).isoformat(),
            "completed_at":(NOW-timedelta(minutes=1)).isoformat(),"issued_at":NOW.isoformat()}).encode()
        sig=self.signer.sign(raw,key="other",domain=DOMAIN)
        p=self.provenance
        source=SourcePolicy(p.run.repository,p.run.repository_id,p.release_tag,p.run.commit,
                            p.run.commit,self.plan.source_tree,p.run.workflow_path,self.plan.workflow_sha256)
        def invoke(policy):
            return adjudicate_source_bound(policy,p,self.plan,members,self.pin,b"producer",b"sig",
                                           raw,sig,"fixture",now=NOW)
        module="tools.ci.release_qualification_observation."
        with patch(module+"retrieve_source",return_value={"commit":p.run.commit}) as get_source, \
             patch(module+"retrieve_verified_contents",return_value=records) as get_records:
            self.assertEqual(invoke(source)["qualification"]["result"]["test_count"],1)
            self.assertEqual(get_source.call_count,2)
            get_records.assert_called_once()
        with patch(module+"retrieve_source") as get_source:
            with self.assertRaises(EvidenceError):
                invoke(replace(source,tree="0"*40))
            get_source.assert_not_called()
        with patch(module+"retrieve_source",side_effect=[{"commit":"a"},{"commit":"b"}]), \
             patch(module+"retrieve_verified_contents",return_value=records):
            with self.assertRaises(EvidenceError): invoke(source)

if __name__=="__main__":
    unittest.main()
