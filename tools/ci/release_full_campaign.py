# SPDX-License-Identifier: Apache-2.0
"""Cross-profile release evidence composition, deliberately incomplete.

This composes the fixed implemented profiles, not the full nine-obligation
release policy. No externally supplied success flags, callbacks or approval.
The independent caller pins the campaign and each subordinate plan.
"""
from dataclasses import dataclass
from tools.ci.github_run_evidence import _check
from tools.ci.release_campaign import MeasurementEvidence, static_plan_digest, adjudicate_campaign
from tools.ci.release_measurements import METRICS
from tools.ci.release_observation import verify_witness as verify_metric_witness
from tools.ci.release_artifact_provenance import verify_statement
from tools.ci.release_qualification_observation import (
    QualificationPlan, plan_binding, witness_bindings, verify_witness,
    adjudicate_source_bound, encode, digest,
)
from tools.ci.release_source_binding import SourcePolicy, retrieve as retrieve_source

KINDS = frozenset({"npm","rust-libtest","go-test-json","lean-axioms","release-artifacts"})
OUTSTANDING = ("complete_dependency_ecosystem_coverage","complete_native_target_inventory",
               "complete_formal_theorem_inventory","genuine_external_testbed",
               "production_observation_and_key_custody","deployment_and_publication_binding")


@dataclass(frozen=True)
class QualificationEvidence:
    source: SourcePolicy
    provenance: object
    plan: QualificationPlan
    members: tuple
    producer_statement: bytes
    producer_signature: bytes
    witness_statement: bytes
    witness_signature: bytes


def source_matches(source, provenance):
    _check(type(source) is SourcePolicy,"independent source policy required")
    source.validate()
    r=provenance.run
    _check((source.repository,source.repository_id,source.release_tag,source.commit,source.workflow_path)
           ==(r.repository,r.repository_id,provenance.release_tag,r.commit,r.workflow_path),
           "campaign source and run disagree")
    return (source.repository,source.repository_id,source.release_tag,source.tag_object,source.commit,source.tree)


def campaign_plan(measurements, metric_sources, qualifications, *, now):
    """Validate global identities and hash the static plan before any I/O."""
    metric_digest=static_plan_digest(measurements,now=now)
    _check(type(metric_sources) is tuple and len(metric_sources)==len(METRICS)
           and all(type(row) is tuple and len(row)==2 and type(row[0]) is str for row in metric_sources),
           "invalid metric source inventory")
    sources=dict(metric_sources)
    _check(set(sources)==set(METRICS) and len(sources)==len(metric_sources),"metric source inventory mismatch")
    _check(type(qualifications) is tuple and len(qualifications)==len(KINDS)
           and all(type(row) is QualificationEvidence and type(row.plan) is QualificationPlan for row in qualifications),
           "invalid qualification inventory")
    _check({row.plan.kind for row in qualifications}==KINDS,"missing or duplicate qualification profile")
    common=None
    producers={}
    observers={}
    artifacts=set()
    pins=[]
    def add(source,p,observer_id,observer_key,label,pin):
        nonlocal common
        identity=source_matches(source,p)+(p.run.branch,)
        if common is None:
            common=identity
        _check(common==identity,"mixed campaign source identity")
        artifact=(p.artifact.repository_id,p.artifact.artifact_id)
        _check(artifact not in artifacts,"reused campaign artifact")
        artifacts.add(artifact)
        for store,name,key in ((producers,p.producer_id,p.producer_public_key),
                               (observers,observer_id,observer_key)):
            _check(store.setdefault(name,key)==key,"inconsistent campaign authority key")
        pins.append((label,pin,source.workflow_path,source.workflow_sha256))
    for row in measurements:
        name=row.observer.measurement.obligation
        _check(row.provenance.policy_sha256==metric_digest,"metric plan digest mismatch")
        add(sources[name],row.provenance,row.observer.observer_id,row.observer.observer_public_key,
            name,metric_digest)
    for row in qualifications:
        pin=plan_binding(row.provenance,row.plan)
        witness_bindings(row.provenance,row.plan,row.members,pin)
        _check((row.source.tree,row.source.workflow_sha256)==(row.plan.source_tree,row.plan.workflow_sha256),
               "collector source plan mismatch")
        add(row.source,row.provenance,row.plan.collector_id,row.plan.collector_public_key,row.plan.kind,pin)
    _check(not set(producers)&set(observers) and not set(producers.values())&set(observers.values()),
           "campaign authority role collision")
    _check(len(set(producers.values()))==len(producers) and len(set(observers.values()))==len(observers),
           "aliased campaign authority identities")
    return digest(encode({"contract":"pf-partial-release-campaign-v1","source":common,
                          "profiles":sorted(pins)}))


def adjudicate(measurements, metric_sources, qualifications, trusted_campaign_sha256, token, *, now):
    pin=campaign_plan(measurements,metric_sources,qualifications,now=now)
    _check(type(trusted_campaign_sha256) is str and trusted_campaign_sha256==pin,"campaign plan mismatch")
    # Authenticate all statements before contacting the provider. Each fixed
    # semantic consumer subsequently repeats its local trust checks.
    for row in measurements:
        verify_metric_witness(row.provenance,row.observer,row.member,row.witness_statement,row.witness_signature,now=now)
        verify_statement(row.provenance,row.producer_statement,row.producer_signature,now=now)
    for row in qualifications:
        verify_witness(row.provenance,row.plan,row.members,row.provenance.policy_sha256,
                       row.witness_statement,row.witness_signature,now=now)
        verify_statement(row.provenance,row.producer_statement,row.producer_signature,now=now)
    sources=tuple(source for _,source in metric_sources)+tuple(row.source for row in qualifications)
    initial=tuple(retrieve_source(source,token) for source in sources)
    metrics=adjudicate_campaign(measurements,measurements[0].provenance.policy_sha256,token,now=now)
    results=[]
    for row in sorted(qualifications,key=lambda r:r.plan.kind):
        value=adjudicate_source_bound(row.source,row.provenance,row.plan,row.members,row.provenance.policy_sha256,
                                     row.producer_statement,row.producer_signature,row.witness_statement,row.witness_signature,
                                     token,now=now)
        _check(type(value) is dict and type(value.get("qualification")) is dict
               and value["qualification"].get("kind")==row.plan.kind
               and value["qualification"].get("plan_sha256")==row.provenance.policy_sha256,
               "unrelated qualification result")
        results.append(value)
    _check(tuple(retrieve_source(source,token) for source in sources)==initial,"campaign source changed")
    return {"contract":"pf-partial-release-campaign-result-v1","campaign_sha256":pin,
            "measurements":metrics,"qualifications":tuple(results),
            "outstanding":OUTSTANDING,"production_approved":False}
