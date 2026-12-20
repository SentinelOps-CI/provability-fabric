# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from datetime import datetime, timedelta, timezone
import json
import unittest
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_measurements import MeasurementPolicy, adjudicate

NOW = datetime(2026, 12, 1, tzinfo=timezone.utc)


class MeasurementTests(unittest.TestCase):
    def fixture(self, obligation, rows):
        p = MeasurementPolicy(obligation, "a" * 40, "test-deployment", NOW-timedelta(days=1),
                              NOW, tuple("case-" + str(i) for i in range(len(rows))))
        report = dict(contract="pf-release-measurements-v1", obligation=obligation,
                      source_commit=p.source_commit, deployment_id=p.deployment_id,
                      window_start=p.window_start.isoformat(), window_end=p.window_end.isoformat(),
                      observations=[dict(case=k, **row) for k,row in zip(p.expected_cases,rows)])
        return p,report

    def verify(self,p,r,now=NOW):
        return adjudicate(p,json.dumps(r).encode(),now=now)

    def test_ni_exact_population_and_threshold(self):
        p,r=self.fixture("noninterference",[{"verdict":"accept"}]*10)
        self.assertEqual(self.verify(p,r)["metrics"]["total"],10)
        r["observations"][1]["verdict"]="unknown"
        with self.assertRaises(EvidenceError): self.verify(p,r)

    def test_slo_inclusive_threshold_and_exact_error_units(self):
        p,r=self.fixture("slo",[{"latency_us":2_000_000,"error":False}]*1000)
        r["observations"][-1]["error"]=True
        self.assertEqual(self.verify(p,r)["metrics"]["errors"],1)
        r["observations"][-2]["error"]=True
        with self.assertRaises(EvidenceError): self.verify(p,r)
        r["observations"][-2]["error"]=False
        for x in r["observations"][-51:]: x["latency_us"]=2_000_001
        with self.assertRaises(EvidenceError): self.verify(p,r)

    def test_completeness_exact_ratio(self):
        p,r=self.fixture("evidence_completeness",[{"complete":True}]*100)
        r["observations"][0]["complete"]=False
        self.assertEqual(self.verify(p,r)["metrics"]["complete"],99)
        r["observations"][1]["complete"]=False
        with self.assertRaises(EvidenceError): self.verify(p,r)

    def test_security_thresholds_and_boolean_integer_rejection(self):
        p,r=self.fixture("security_metrics",[dict(injection_blocked=True,abac_violations=0,pii_count=0)]*100)
        for x in r["observations"][:5]: x["injection_blocked"]=False
        r["observations"][0]["pii_count"]=50_000
        self.assertEqual(self.verify(p,r)["metrics"]["blocked"],95)
        r["observations"][0]["pii_count"]=50_001
        with self.assertRaises(EvidenceError): self.verify(p,r)
        r["observations"][0]["pii_count"]=0
        for invalid in (1,True,-1):
            r["observations"][0]["abac_violations"]=invalid
            with self.assertRaises(EvidenceError): self.verify(p,r)

    def test_missing_duplicate_substitution_and_freshness(self):
        p,r=self.fixture("noninterference",[{"verdict":"accept"}]*2)
        with self.assertRaises(EvidenceError): self.verify(p,r,NOW+timedelta(minutes=16))
        with self.assertRaises(EvidenceError): self.verify(replace(p,source_commit="b"*40),r)
        with self.assertRaises(EvidenceError): self.verify(replace(p,expected_cases=()),r)
        for bad in ([],[r["observations"][0]]*2,[r["observations"][0],{"case":"other","verdict":"accept"}]):
            with self.assertRaises(EvidenceError): self.verify(p,{**r,"observations":bad})
        with self.assertRaises(EvidenceError):
            adjudicate(p,b'{"obligation":"x","obligation":"y"}',now=NOW)


if __name__ == "__main__":
    unittest.main()
