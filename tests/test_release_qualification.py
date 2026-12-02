# SPDX-License-Identifier: Apache-2.0
import json
import unittest
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_qualification import (
    NPM_CASES, SEVERITIES, adjudicate_npm, adjudicate_libtest, adjudicate_lean_axioms, adjudicate_go_test, digest,
)

def encode(value):
    return json.dumps(value).encode()

def report(severity=None):
    counts = dict.fromkeys(SEVERITIES, 0)
    findings = {}
    if severity:
        counts[severity] = 1
        findings["ws"] = {"name":"ws","severity":severity,"nodes":["node_modules/ws"]}
    return {"auditReportVersion":2,"vulnerabilities":findings,
            "metadata":{"vulnerabilities":counts|{"total":sum(counts.values())},"dependencies":{"total":2}}}

class QualificationTests(unittest.TestCase):
    def setUp(self):
        lock = encode({"lockfileVersion":3,"packages":{"":{},"node_modules/ws":{"version":"8.23.0"}}})
        self.locks = {path:lock for path,_ in NPM_CASES.values()}
        self.pins = {path:digest(raw) for path,raw in self.locks.items()}
        self.reports = {case:(encode(report()),0) for case in NPM_CASES}

    def test_exact_npm_scope_and_thresholds(self):
        self.assertEqual(len(adjudicate_npm(self.locks,self.pins,self.reports)),8)
        for case, severity in (("ledger-standalone-production","high"),
                               ("sdk-standalone-all","low"),("demo-standalone-all","moderate")):
            with self.subTest(case=case), self.assertRaises(EvidenceError):
                adjudicate_npm(self.locks,self.pins,self.reports|{case:(encode(report(severity)),1)})
        for case, severity, status in (("ledger-workspace-all","critical",1),
                                      ("ledger-workspace-production","moderate",1),
                                      ("demo-standalone-all","low",0)):
            self.assertEqual(len(adjudicate_npm(self.locks,self.pins,self.reports|
                                              {case:(encode(report(severity)),status)})),8)

    def test_incomplete_or_relabelled_audit_rejected(self):
        cases = dict(self.reports)
        cases.pop("sdk-standalone-all")
        with self.assertRaises(EvidenceError):
            adjudicate_npm(self.locks,self.pins,cases)
        bad = report("high")
        bad["metadata"]["vulnerabilities"] = report()["metadata"]["vulnerabilities"]
        for raw in (encode(bad), b'{"auditReportVersion":2,"auditReportVersion":2}',
                    encode(report()|{"error":{}})):
            with self.assertRaises(EvidenceError):
                adjudicate_npm(self.locks,self.pins,self.reports|{"ledger-standalone-all":(raw,0)})
        with self.assertRaises(EvidenceError):
            adjudicate_npm(self.locks,self.pins|{"package-lock.json":"0"*64},self.reports)

    def test_native_actual_names_and_count(self):
        raw = b"running 2 tests\ntest module::a ... ok\ntest module::b ... ok\ntest result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n"
        expected = ("module::a","module::b")
        self.assertEqual(adjudicate_libtest(raw,expected,0)["test_count"],2)
        for bad in (raw.replace(b"module::b",b"module::a"),raw.replace(b"... ok",b"... ignored"),
                    raw.replace(b"0 failed",b"1 failed"),raw+raw):
            with self.assertRaises(EvidenceError): adjudicate_libtest(bad,expected,0)
        with self.assertRaises(EvidenceError): adjudicate_libtest(raw,expected,1)

    def test_go_exact_uncached_event_lifecycle(self):
        def row(action, pkg="example/a", **fields):
            return {"Time":"2026-12-02T00:00:00Z","Action":action,"Package":pkg,**fields}
        events=[row("start"),row("start","example/b"),
                row("run",Test="TestA"),row("pause",Test="TestA"),
                row("run","example/b",Test="TestB"),row("pass","example/b",Test="TestB"),
                row("pass","example/b"),row("cont",Test="TestA"),
                row("output",Test="TestA",Output="ok\n"),row("pass",Test="TestA"),row("pass")]
        def stream(rows):
            return b"".join(encode(r)+b"\n" for r in rows)
        expected={"example/a":("TestA",),"example/b":("TestB",)}
        raw=stream(events)
        self.assertEqual(adjudicate_go_test(raw,expected,0)["test_count"],2)
        for bad in (events[:-1], events+[row("start")],
                    events[:2]+events[3:],events[:8]+[row("skip",Test="TestA")]+events[9:],
                    events[:8]+[row("fail",Test="TestA")]+events[9:],
                    events[:8]+[row("output",Output="ok example/a (cached)\n")]+events[8:],
                    events[:2]+[row("run",Test="Other")]+events[2:],
                    events[:6]+[row("pass","example/b",Test="TestB")]+events[6:]):
            with self.subTest(bad=bad), self.assertRaises(EvidenceError):
                adjudicate_go_test(stream(bad),expected,0)
        for bad in (raw[:-1],raw+b'{"Time":"2026-12-02T00:00:00Z","Action":"start","Action":"pass","Package":"example/a"}\n'):
            with self.assertRaises(EvidenceError):
                adjudicate_go_test(bad,expected,0)
        with self.assertRaises(EvidenceError): adjudicate_go_test(raw,expected,1)
        with self.assertRaises(EvidenceError): adjudicate_go_test(raw,{"example/a":("TestA",)},0)

    def test_formal_exact_declarations_and_axioms(self):
        raw = b"'PF.a' depends on axioms: [propext]\n'PF.b' does not depend on any axioms\n"
        expected = {"PF.a":("propext",),"PF.b":()}
        self.assertEqual(adjudicate_lean_axioms(raw,expected,0)["declaration_count"],2)
        for bad in (raw.replace(b"propext",b"sorryAx"),raw.replace(b"PF.b",b"PF.a"),
                    raw+b"warning: unexpected\n",raw.splitlines()[0]):
            with self.assertRaises(EvidenceError): adjudicate_lean_axioms(bad,expected,0)
        with self.assertRaises(EvidenceError): adjudicate_lean_axioms(raw,expected,1)

if __name__ == "__main__":
    unittest.main()
