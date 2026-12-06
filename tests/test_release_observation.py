# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from datetime import timedelta
import hashlib
import json
import subprocess
from unittest.mock import patch
import unittest
import test_release_artifact_provenance as fixture_module
NOW = fixture_module.NOW
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_archive_contents import MemberPolicy, VerifiedMember
from tools.ci.release_measurements import MeasurementPolicy
from tools.ci.release_observation import DOMAIN, ObservationPolicy, expected_bindings, retrieve_adjudicated_measurement


class ObservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Reuse the existing native disposable key fixture, not the test suite.
        cls.fixture = fixture_module.ProvenanceTests()
        fixture_module.ProvenanceTests.setUpClass()
        cls.addClassCleanup(fixture_module.ProvenanceTests.doClassCleanups)
        cls.provenance = cls.fixture.policy
        other = subprocess.check_output(["openssl", "pkey", "-in", str(cls.fixture.root/"other"),
                                         "-pubout", "-outform", "DER"])
        cls.measurement = MeasurementPolicy("noninterference", "a"*40, "fixture",
                                            NOW-timedelta(hours=24), NOW, ("a", "b"))
        cls.observer = ObservationPolicy(cls.measurement, "independent-observer", other[-32:], "ni.json")

    def make_case(self, verdict="accept"):
        m = self.measurement
        data = json.dumps({"contract":"pf-release-measurements-v1", "obligation":m.obligation,
                           "source_commit":m.source_commit, "deployment_id":m.deployment_id,
                           "window_start":m.window_start.isoformat(), "window_end":m.window_end.isoformat(),
                           "observations":[{"case":"a","verdict":verdict},{"case":"b","verdict":"accept"}]}).encode()
        member = MemberPolicy("ni.json",len(data),hashlib.sha256(data).hexdigest())
        return member, data

    def statement(self, member, observer=None, **updates):
        payload = expected_bindings(self.provenance, observer or self.observer, member, now=NOW)
        return json.dumps(payload | {"issued_at":NOW.isoformat()} | updates).encode()

    def invoke(self, member, raw, witness=None, sig=None, observer=None):
        witness = self.statement(member) if witness is None else witness
        sig = self.fixture.sign(witness,key="other",domain=DOMAIN) if sig is None else sig
        return retrieve_adjudicated_measurement(self.provenance,observer or self.observer,member,
                   b"producer-statement",b"producer-signature",witness,sig,"fixture",now=NOW)

    def test_real_observer_signature_then_semantic_result(self):
        member,raw=self.make_case()
        with patch("tools.ci.release_observation.retrieve_verified_contents",
                   return_value=(VerifiedMember(member.name,raw,member.sha256),)) as retrieve:
            self.assertEqual(self.invoke(member,raw)["metrics"],{"accepted":2,"total":2})
            retrieve.assert_called_once()

    def test_valid_signature_does_not_override_failed_metric(self):
        member,raw=self.make_case("deny")
        with patch("tools.ci.release_observation.retrieve_verified_contents",
                   return_value=(VerifiedMember(member.name,raw,member.sha256),)):
            with self.assertRaises(EvidenceError): self.invoke(member,raw)

    def test_wrong_key_wrong_domain_and_changed_population_reject_before_network(self):
        member,raw=self.make_case()
        statement=self.statement(member)
        for witness,sig,observer in (
            (statement,self.fixture.sign(statement,key="trusted",domain=DOMAIN),self.observer),
            (statement,self.fixture.sign(statement,key="other"),self.observer),
            (statement,None,replace(self.observer,observer_public_key=self.provenance.producer_public_key)),
            (statement,None,replace(self.observer,measurement=replace(self.measurement,expected_cases=("a","c")))),
            (self.statement(member,member_size=0),None,self.observer),
            (self.statement(member,issued_at=(NOW-timedelta(seconds=1)).isoformat()),None,self.observer),
        ):
            with self.subTest(observer=observer,witness=witness), patch("tools.ci.release_observation.retrieve_verified_contents") as retrieve:
                with self.assertRaises(EvidenceError): self.invoke(member,raw,witness,sig,observer)
                retrieve.assert_not_called()


if __name__ == "__main__":
    unittest.main()
