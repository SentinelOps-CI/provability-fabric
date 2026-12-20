# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest
from unittest.mock import patch

from test_release_campaign import CampaignTests
from test_release_artifact_provenance import NOW
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_archive_contents import MemberPolicy
from tools.ci.release_qualification import NPM_CASES
from tools.ci.release_qualification_observation import QualificationPlan, plan_binding
from tools.ci.release_source_binding import SourcePolicy
from tools.ci.release_full_campaign import QualificationEvidence, campaign_plan, adjudicate, KINDS


class CrossProfileTests(unittest.TestCase):
    def setUp(self):
        fixture=CampaignTests()
        fixture.setUp()
        self.metrics=fixture.rows
        def source(p):
            return SourcePolicy(p.run.repository,p.run.repository_id,p.release_tag,p.run.commit,
                                p.run.commit,"d"*40,p.run.workflow_path,"e"*64)
        self.sources=tuple((row.observer.measurement.obligation,source(row.provenance)) for row in self.metrics)
        rows=[]
        plans={"npm":tuple(sorted((path,"1"*64) for path in {p for p,_ in NPM_CASES.values()})),
               "rust-libtest":(("tests",("module::test",)),),
               "go-test-json":(("example/pkg",("TestOne",)),),
               "lean-axioms":(("PF.test",()),),
               "release-artifacts":(("deliverables/pf",(1,"2"*64)),)}
        for i,(kind,expected) in enumerate(plans.items(),100):
            base=self.metrics[0].provenance
            p=replace(base,run=replace(base.run,run_id=i),artifact=replace(base.artifact,run_id=i,
                artifact_id=i,name="artifact-"+kind),job_id=i,policy_sha256="0"*64)
            plan=QualificationPlan(kind,"collector",b"q"*32,"d"*40,"e"*64,"f"*64,expected)
            p=replace(p,policy_sha256=plan_binding(p,plan))
            members=[MemberPolicy("execution.json",1,"3"*64)]
            if kind=="npm":
                members.extend(MemberPolicy("locks/"+path,1,"4"*64) for path,_ in expected)
                members.extend(MemberPolicy("reports/"+case+".json",1,"5"*64) for case in NPM_CASES)
            elif kind=="release-artifacts":
                members.append(MemberPolicy("deliverables/pf",1,"2"*64))
            else:
                members.append(MemberPolicy("execution.log",1,"6"*64))
            rows.append(QualificationEvidence(source(p),p,plan,tuple(members),b"p",b"s",b"w",b"s"))
        self.rows=tuple(rows)
        self.pin=campaign_plan(self.metrics,self.sources,self.rows,now=NOW)

    def test_global_plan_order_and_identity(self):
        self.assertEqual(campaign_plan(self.metrics[::-1],self.sources[::-1],self.rows[::-1],now=NOW),self.pin)
        first=self.rows[0]
        for rows in (self.rows[:-1],(first,)*len(self.rows),
                     (replace(first,source=replace(first.source,tag_object="c"*40)),)+self.rows[1:],
                     (replace(first,source=replace(first.source,tree="c"*40)),)+self.rows[1:]):
            with self.assertRaises(EvidenceError):
                campaign_plan(self.metrics,self.sources,rows,now=NOW)

    def test_cross_profile_authority_and_artifact_reuse(self):
        row=self.rows[0]
        p=replace(row.provenance,producer_id="observer",producer_public_key=b"o"*32)
        p=replace(p,policy_sha256=plan_binding(p,row.plan))
        conflict=replace(row,provenance=p)
        with self.assertRaises(EvidenceError):
            campaign_plan(self.metrics,self.sources,(conflict,)+self.rows[1:],now=NOW)
        p=replace(row.provenance,artifact=replace(row.provenance.artifact,
                    artifact_id=self.metrics[0].provenance.artifact.artifact_id))
        with self.assertRaises(EvidenceError):
            campaign_plan(self.metrics,self.sources,(replace(row,provenance=p),)+self.rows[1:],now=NOW)

    def test_no_network_on_unpinned_campaign_or_signature_failure(self):
        with patch("tools.ci.release_full_campaign.retrieve_source") as get:
            with self.assertRaises(EvidenceError):
                adjudicate(self.metrics,self.sources,self.rows,"0"*64,"fixture",now=NOW)
            with patch("tools.ci.release_full_campaign.verify_metric_witness",side_effect=EvidenceError("bad signature")):
                with self.assertRaises(EvidenceError):
                    adjudicate(self.metrics,self.sources,self.rows,self.pin,"fixture",now=NOW)
            get.assert_not_called()

    def test_composition_never_approves_and_rejects_drift(self):
        mod="tools.ci.release_full_campaign."
        def result(source,p,plan,*args,**kwargs):
            return {"source":{},"qualification":{"kind":plan.kind,"plan_sha256":p.policy_sha256}}
        with patch(mod+"verify_metric_witness"),patch(mod+"verify_statement"),patch(mod+"verify_witness"), \
             patch(mod+"retrieve_source",return_value={"commit":"a"}) as get, \
             patch(mod+"adjudicate_campaign",return_value=tuple()) as metrics, \
             patch(mod+"adjudicate_source_bound",side_effect=result) as qualify:
            value=adjudicate(self.metrics,self.sources,self.rows,self.pin,"fixture",now=NOW)
            self.assertFalse(value["production_approved"])
            self.assertIn("genuine_external_testbed",value["outstanding"])
            self.assertEqual({x["qualification"]["kind"] for x in value["qualifications"]},KINDS)
            self.assertEqual(qualify.call_count,5)
            self.assertEqual(get.call_count,18)
            metrics.assert_called_once()
            get.side_effect=[{"commit":"a"}]*9+[{"commit":"b"}]*9
            with self.assertRaises(EvidenceError):
                adjudicate(self.metrics,self.sources,self.rows,self.pin,"fixture",now=NOW)


if __name__=="__main__":
    unittest.main()
