# SPDX-License-Identifier: Apache-2.0
"""Candidate two-authority binding for one measurement obligation.

An externally provisioned independent observation key signs the exact member,
population, source, deployment and release identity. Separate keys are a
necessary boundary, not proof that organizational independence exists.
"""
from dataclasses import dataclass
from datetime import datetime, timedelta
import hashlib
import json

from tools.ci.github_run_evidence import EvidenceError, _check, _json_object, _timestamp
from tools.ci.release_artifact_provenance import ProvenancePolicy, _verify_ed25519, retrieve_verified_contents
from tools.ci.release_archive_contents import MemberPolicy
from tools.ci.release_measurements import MeasurementPolicy, adjudicate, validate_policy, ID

DOMAIN = b"PF-RELEASE-INDEPENDENT-OBSERVATION-V1\x00"
MAX_WITNESS = 16 * 1024


@dataclass(frozen=True)
class ObservationPolicy:
    measurement: MeasurementPolicy
    observer_id: str
    observer_public_key: bytes
    member_name: str


def population_digest(cases):
    return hashlib.sha256(json.dumps(sorted(cases), ensure_ascii=True,
                                     separators=(",", ":")).encode("ascii")).hexdigest()


def expected_bindings(provenance, observer, member, *, now):
    _check(type(provenance) is ProvenancePolicy and type(observer) is ObservationPolicy
           and type(member) is MemberPolicy, "invalid observation authority policy")
    release = provenance.bindings()
    m = observer.measurement
    validate_policy(m, now=now)
    _check(m.source_commit == provenance.run.commit, "measurement/source mismatch")
    _check(type(observer.observer_id) is str and ID.fullmatch(observer.observer_id)
           and observer.observer_id != provenance.producer_id
           and type(observer.observer_public_key) is bytes
           and len(observer.observer_public_key) == 32
           and observer.observer_public_key != provenance.producer_public_key,
           "independent observation authority required")
    _check(observer.member_name == member.name, "unexpected measurement member")
    return {
        "contract": "pf-release-independent-observation-v1",
        "release_binding_sha256": hashlib.sha256(json.dumps(
            release, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")).hexdigest(),
        "observer_id": observer.observer_id,
        "obligation": m.obligation,
        "deployment_id": m.deployment_id,
        "window_start": m.window_start.isoformat(),
        "window_end": m.window_end.isoformat(),
        "population_sha256": population_digest(m.expected_cases),
        "population_count": len(m.expected_cases),
        "member_name": member.name,
        "member_size": member.size,
        "member_sha256": member.sha256,
    }


def verify_witness(provenance, observer, member, statement, signature, *, now):
    expected = expected_bindings(provenance, observer, member, now=now)
    _check(type(statement) is bytes and 0 < len(statement) <= MAX_WITNESS
           and type(signature) is bytes and len(signature) == 64,
           "invalid independent witness encoding")
    _verify_ed25519(observer.observer_public_key, statement, signature, domain=DOMAIN)
    try:
        value = json.loads(statement.decode("utf-8"), object_pairs_hook=_json_object)
    except (UnicodeError, ValueError, RecursionError):
        raise EvidenceError("invalid independent witness JSON") from None
    _check(type(value) is dict and set(value) == set(expected) | {"issued_at"}
           and all(type(value[k]) is type(v) and value[k] == v for k,v in expected.items()),
           "independent observation binding mismatch")
    issued = _timestamp(value["issued_at"])
    _check(observer.measurement.window_end <= issued <= now
           and now - issued <= timedelta(minutes=15),
           "independent witness outside freshness window")


def retrieve_adjudicated_measurement(provenance, observer, member,
                                      producer_statement, producer_signature,
                                      witness_statement, witness_signature, token, *, now):
    """Authenticate both assertions, retrieve exact evidence, recompute one metric.

    No candidate-provided callback, producer key selection or pass flag. Returns
    a single measured obligation result, never a production approval.
    """
    verify_witness(provenance, observer, member, witness_statement, witness_signature, now=now)
    verified = retrieve_verified_contents(provenance, (member,), producer_statement,
                                          producer_signature, token, now=now)
    _check(type(verified) is tuple and len(verified) == 1, "unexpected verified inventory")
    record = verified[0]
    _check(record.name == member.name and len(record.data) == member.size
           and hashlib.sha256(record.data).hexdigest() == member.sha256,
           "verified member identity mismatch")
    return adjudicate(observer.measurement, record.data, now=now)
