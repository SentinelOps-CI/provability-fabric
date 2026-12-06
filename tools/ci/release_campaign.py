# SPDX-License-Identifier: Apache-2.0
"""Coherent four-metric campaign composition; deliberately no release approval.

The trusted operator fixes the plan and its digest before collection. Run IDs,
artifact hashes and detached signatures are evidence-specific and not part of
the static plan. Each remains individually bound by the provenance verifier.
"""
from dataclasses import dataclass
import hashlib
from datetime import timedelta
import json

from tools.ci.github_run_evidence import _check
from tools.ci.release_artifact_provenance import ProvenancePolicy
from tools.ci.release_archive_contents import MemberPolicy, validate_members
from tools.ci.release_measurements import METRICS
from tools.ci.release_observation import (
    ObservationPolicy, expected_bindings, population_digest, retrieve_adjudicated_measurement,
)


@dataclass(frozen=True)
class MeasurementEvidence:
    provenance: ProvenancePolicy
    observer: ObservationPolicy
    member: MemberPolicy
    producer_statement: bytes
    producer_signature: bytes
    witness_statement: bytes
    witness_signature: bytes


def static_plan_digest(rows, *, now):
    """Hash a complete, coherent, operator-provisioned measurement plan.

    Excludes candidate-specific evidence identities, never their later checks.
    All static authority, population, time, source and workflow requirements
    are included. No externally supplied pass flags are accepted.
    """
    _check(type(rows) is tuple and len(rows) == len(METRICS)
           and all(type(row) is MeasurementEvidence for row in rows),
           "invalid measurement campaign inventory")
    seen = set()
    archive_ids = set()
    producer_keys = {}
    observer_keys = {}
    common = None
    plans = []
    for row in rows:
        p, o, member = row.provenance, row.observer, row.member
        validate_members((member,))
        expected_bindings(p, o, member, now=now)
        m, r, a = o.measurement, p.run, p.artifact
        _check(m.obligation not in seen, "duplicate measurement obligation")
        seen.add(m.obligation)
        identity = (r.repository, r.repository_id, r.branch, r.commit, p.release_tag,
                    m.deployment_id, m.window_start.isoformat(), m.window_end.isoformat())
        if common is None:
            common = identity
        _check(common == identity, "mixed release, deployment or observation window")
        archive_id = (a.repository_id, a.artifact_id)
        _check(archive_id not in archive_ids, "reused measurement artifact identity")
        archive_ids.add(archive_id)
        for store, name, key in (
            (producer_keys, p.producer_id, p.producer_public_key),
            (observer_keys, o.observer_id, o.observer_public_key),
        ):
            _check(store.setdefault(name, key) == key, "inconsistent authority key")
        plans.append({
            "obligation": m.obligation,
            "population_sha256": population_digest(m.expected_cases),
            "population_count": len(m.expected_cases),
            "producer_id": p.producer_id,
            "producer_key": p.producer_public_key.hex(),
            "observer_id": o.observer_id,
            "observer_key": o.observer_public_key.hex(),
            "workflow_id": r.workflow_id,
            "workflow_path": r.workflow_path,
            "required_jobs": [[name, list(steps)] for name, steps in r.required],
            "producer_job": p.job_name,
            "run_max_age_us": r.max_age // timedelta(microseconds=1),
            "statement_max_age_us": p.max_age // timedelta(microseconds=1),
            "artifact_name": a.name,
            "member_name": member.name,
        })
    _check(seen == set(METRICS), "missing measurement obligations")
    _check(not (set(producer_keys) & set(observer_keys))
           and not (set(producer_keys.values()) & set(observer_keys.values())),
           "producer/observer role collision across campaign")
    _check(len(set(producer_keys.values())) == len(producer_keys)
           and len(set(observer_keys.values())) == len(observer_keys),
           "aliased authority identities")
    plan = {"contract": "pf-four-metric-campaign-v1", "identity": common,
            "metrics_contract": "pf-release-measurements-v1",
            "obligations": sorted(plans, key=lambda row: row["obligation"])}
    return hashlib.sha256(json.dumps(plan, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=True).encode("ascii")).hexdigest()


def adjudicate_campaign(rows, trusted_plan_sha256, token, *, now):
    """Return four recomputed results only if the entire campaign qualifies.

    The expected plan digest must be supplied from an independent protected
    policy store. This function does not fetch or trust a candidate plan.
    Five other release obligations and publication authorization are absent.
    """
    digest = static_plan_digest(rows, now=now)
    _check(type(trusted_plan_sha256) is str and trusted_plan_sha256 == digest
           and all(row.provenance.policy_sha256 == digest for row in rows),
           "measurement plan digest mismatch")
    results = []
    for row in sorted(rows, key=lambda item: item.observer.measurement.obligation):
        value = retrieve_adjudicated_measurement(
            row.provenance, row.observer, row.member, row.producer_statement,
            row.producer_signature, row.witness_statement, row.witness_signature,
            token, now=now)
        _check(type(value) is dict
               and value.get("obligation") == row.observer.measurement.obligation
               and value.get("measurement_sha256") == row.member.sha256,
               "unrelated semantic result")
        results.append(value)
    return tuple(results)
