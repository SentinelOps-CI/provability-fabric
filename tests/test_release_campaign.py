# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from datetime import timedelta
import unittest
from unittest.mock import patch

from tools.ci.github_run_evidence import EvidenceError, Policy
from tools.ci.github_artifact_evidence import ArtifactPolicy
from tools.ci.release_artifact_provenance import ProvenancePolicy
from tools.ci.release_archive_contents import MemberPolicy
from tools.ci.release_measurements import MeasurementPolicy, METRICS
from tools.ci.release_observation import ObservationPolicy
from tools.ci.release_campaign import MeasurementEvidence, static_plan_digest, adjudicate_campaign
from test_release_artifact_provenance import NOW


class CampaignTests(unittest.TestCase):
    def setUp(self):
        rows = []
        for i, name in enumerate(METRICS, 1):
            run = Policy("owner/repo", 1, 2, ".github/workflows/ci.yml", "main",
                         "a"*40, 10+i, 1, (("producer", ("test",)),))
            artifact = ArtifactPolicy("owner/repo", 1, 10+i, 20+i, "archive-"+name,
                                      "main", "a"*40, "b"*64)
            provenance = ProvenancePolicy(run, artifact, "v1.2.3", "0"*64,
                                          "producer", b"p"*32, 30+i, "producer")
            measurement = MeasurementPolicy(name,"a"*40,"deployment",
                                            NOW-timedelta(hours=24),NOW,("a","b"))
            observer = ObservationPolicy(measurement,"observer",b"o"*32,name+".json")
            member = MemberPolicy(name+".json", 12, "c"*64)
            rows.append(MeasurementEvidence(provenance,observer,member,b"p",b"s",b"w",b"s"))
        self.digest = static_plan_digest(tuple(rows),now=NOW)
        self.rows = tuple(replace(row,provenance=replace(row.provenance,policy_sha256=self.digest))
                          for row in rows)

    def check(self, rows=None, digest=None):
        return adjudicate_campaign(self.rows if rows is None else rows,
                                   self.digest if digest is None else digest,"fixture",now=NOW)

    def test_all_four_and_order_independent_plan(self):
        self.assertEqual(static_plan_digest(self.rows[::-1],now=NOW),self.digest)
        def result(p,o,m,*args,**kw):
            return {"obligation":o.measurement.obligation,"measurement_sha256":m.sha256,"metrics":{}}
        with patch("tools.ci.release_campaign.retrieve_adjudicated_measurement",side_effect=result) as verify:
            self.assertEqual({r["obligation"] for r in self.check()},set(METRICS))
            self.assertEqual(verify.call_count,4)

    def test_plan_mismatch_rejects_before_network(self):
        a,b,c,d=self.rows
        changes=(
            (a,b,c), (a,a,c,d),
            (replace(a,observer=replace(a.observer,measurement=replace(a.observer.measurement,deployment_id="other"))),b,c,d),
            (replace(a,observer=replace(a.observer,measurement=replace(a.observer.measurement,expected_cases=("a","z")))),b,c,d),
            (replace(a,provenance=replace(a.provenance,policy_sha256="f"*64)),b,c,d),
            (replace(a,observer=replace(a.observer,observer_id="producer")),b,c,d),
            (replace(a,observer=replace(a.observer,observer_public_key=b"p"*32)),b,c,d),
        )
        with patch("tools.ci.release_campaign.retrieve_adjudicated_measurement") as verify:
            for rows in changes:
                with self.subTest(rows=rows), self.assertRaises(EvidenceError):
                    self.check(rows)
            with self.assertRaises(EvidenceError): self.check(digest="f"*64)
            verify.assert_not_called()

    def test_failed_obligation_never_returns_partial_campaign(self):
        with patch("tools.ci.release_campaign.retrieve_adjudicated_measurement",
                   side_effect=EvidenceError("threshold failed")) as verify:
            with self.assertRaises(EvidenceError): self.check()
            verify.assert_called_once()


if __name__ == "__main__":
    unittest.main()
