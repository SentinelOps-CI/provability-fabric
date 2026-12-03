# SPDX-License-Identifier: Apache-2.0
"""Signed independent collector binding for narrowly typed qualification results.

The policy comes from outside the candidate. A verified collector assertion
binds an observed checkout and exact evidence bytes, but does not establish
organizational independence or tag protection. No publication authorization.
"""
from dataclasses import dataclass
from datetime import datetime, timedelta
import hashlib
import json
import re

from tools.ci.github_run_evidence import _check, _timestamp
from tools.ci.release_artifact_provenance import ProvenancePolicy, _verify_ed25519, retrieve_verified_contents
from tools.ci.release_archive_contents import MemberPolicy, validate_members
from tools.ci.release_source_binding import SourcePolicy, retrieve as retrieve_source
from tools.ci.release_qualification import NPM_CASES, adjudicate_npm, adjudicate_libtest, adjudicate_lean_axioms, adjudicate_go_test, validate_go_population, parse, digest

DOMAIN = b"PF-RELEASE-QUALIFICATION-OBSERVATION-V1\x00"
ID = re.compile(r"[A-Za-z0-9_.:/-]{1,128}\Z")
SHA = re.compile(r"[0-9a-f]{64}\Z")
GIT = re.compile(r"[0-9a-f]{40}\Z")
MAX_WITNESS = 32768


@dataclass(frozen=True)
class QualificationPlan:
    kind: str
    collector_id: str
    collector_public_key: bytes
    source_tree: str
    workflow_sha256: str
    toolchain_sha256: str
    # Immutable tuple of (name, expected hash or tuple of names). For native
    # tests the single row key is "tests"; for Lean each key is a declaration.
    expected: tuple
    max_age: timedelta = timedelta(hours=24)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",",":"), ensure_ascii=True).encode("ascii")


def plan_binding(provenance, plan):
    _check(type(provenance) is ProvenancePolicy and type(plan) is QualificationPlan,
           "invalid qualification policy")
    p = provenance.bindings()
    _check(type(plan.kind) is str and plan.kind in ("npm", "rust-libtest", "lean-axioms", "go-test-json", "release-artifacts")
           and type(plan.collector_id) is str and ID.fullmatch(plan.collector_id)
           and plan.collector_id != provenance.producer_id
           and type(plan.collector_public_key) is bytes and len(plan.collector_public_key) == 32
           and plan.collector_public_key != provenance.producer_public_key,
           "invalid or nonindependent collector")
    _check(type(plan.source_tree) is str and GIT.fullmatch(plan.source_tree)
           and all(type(s) is str and SHA.fullmatch(s) for s in (plan.workflow_sha256, plan.toolchain_sha256))
           and type(plan.max_age) is timedelta and timedelta(0) < plan.max_age <= provenance.max_age,
           "invalid source or freshness policy")
    _check(type(plan.expected) is tuple and 0 < len(plan.expected) <= 100000
           and all(type(row) is tuple and len(row)==2 and type(row[0]) is str
                   for row in plan.expected), "invalid expected inventory")
    expected = dict(plan.expected)
    _check(len(expected) == len(plan.expected), "duplicate expected inventory")
    if plan.kind == "npm":
        _check(set(expected) == {path for path,_ in NPM_CASES.values()}
               and all(type(x) is str and SHA.fullmatch(x) for x in expected.values()),
               "invalid npm lock plan")
    elif plan.kind == "release-artifacts":
        # The deliverable population and hashes are fixed independently of
        # the archive, not inferred from its manifest or a producer assertion.
        _check(all(type(v) is tuple and len(v)==2 and type(v[0]) is int
                   and v[0]>0 and type(v[1]) is str for v in expected.values())
               and all(name.startswith("deliverables/") for name in expected),
               "invalid release deliverable plan")
        validate_members(tuple(MemberPolicy(name, size, sha) for name,(size,sha) in expected.items()))
    else:
        _check(all(type(v) is tuple and all(type(x) is str for x in v)
                   for v in expected.values()), "invalid qualification population")
        if plan.kind == "rust-libtest":
            _check(set(expected) == {"tests"} and bool(expected["tests"]), "invalid native population")
        elif plan.kind == "go-test-json":
            validate_go_population(expected)
    static = {
        "contract":"pf-release-qualification-plan-v1",
        "kind":plan.kind, "repository":p["repository"], "repository_id":p["repository_id"],
        "source_branch":p["source_branch"], "source_commit":p["source_commit"], "release_tag":p["release_tag"],
        "source_tree":plan.source_tree, "workflow_sha256":plan.workflow_sha256,
        "toolchain_sha256":plan.toolchain_sha256, "workflow_id":p["workflow_id"],
        "workflow_path":p["workflow_path"], "producer_id":p["producer_id"],
        "producer_key":provenance.producer_public_key.hex(), "job_name":p["job_name"],
        "required_jobs":provenance.run.required, "artifact_name":p["artifact_name"],
        "collector_id":plan.collector_id,"collector_key":plan.collector_public_key.hex(),
        "max_age_us":plan.max_age//timedelta(microseconds=1),
        "run_max_age_us":provenance.run.max_age//timedelta(microseconds=1),
        "producer_max_age_us":provenance.max_age//timedelta(microseconds=1),
        "expected":expected,
    }
    return digest(encode(static))


def witness_bindings(provenance, plan, members, trusted_plan_sha256):
    static = plan_binding(provenance, plan)
    _check(type(trusted_plan_sha256) is str and trusted_plan_sha256 == static
           and provenance.policy_sha256 == static, "qualification plan mismatch")
    validate_members(members)
    expected_names = {"execution.json"}
    if plan.kind == "npm":
        expected_names |= {"locks/"+p for p,_ in NPM_CASES.values()}
        expected_names |= {"reports/"+case+".json" for case in NPM_CASES}
    elif plan.kind == "release-artifacts":
        expected_names |= set(dict(plan.expected))
        pins=dict(plan.expected)
        _check(all((m.size,m.sha256)==pins[m.name] for m in members
                   if m.name in pins), "release deliverable differs from independent pin")
    else:
        expected_names.add("execution.log")
    _check({m.name for m in members} == expected_names, "qualification archive inventory mismatch")
    return {
        "contract":"pf-release-qualification-observation-v1",
        "release_binding_sha256":digest(encode(provenance.bindings())),
        "plan_sha256":static, "collector_id":plan.collector_id,
        "kind":plan.kind, "checkout_commit":provenance.run.commit,
        "checkout_tree":plan.source_tree, "workflow_sha256":plan.workflow_sha256,
        "toolchain_sha256":plan.toolchain_sha256,
        "members_sha256":digest(encode(sorted((m.name,m.size,m.sha256) for m in members))),
    }


def verify_witness(provenance, plan, members, trusted_plan_sha256, statement, signature, *, now):
    expected = witness_bindings(provenance,plan,members,trusted_plan_sha256)
    _check(type(statement) is bytes and 0 < len(statement) <= MAX_WITNESS
           and type(signature) is bytes and len(signature)==64
           and isinstance(now,datetime) and now.utcoffset() is not None,
           "invalid collector statement or clock")
    _verify_ed25519(plan.collector_public_key,statement,signature,domain=DOMAIN)
    observed = parse(statement)
    _check(set(observed)==set(expected)|{"started_at","completed_at","issued_at"}
           and all(type(observed[k]) is type(v) and observed[k]==v for k,v in expected.items()),
           "collector evidence binding mismatch")
    start,end,issued = (_timestamp(observed[k]) for k in ("started_at","completed_at","issued_at"))
    _check(start <= end <= issued <= now and now-start <= plan.max_age,
           "collector observation outside freshness window")
    return start, end


def adjudicate(provenance, plan, members, trusted_plan_sha256, producer_statement,
               producer_signature, witness_statement, witness_signature, token, *, now):
    """Authenticate both authorities before fetching and adjudicating exact bytes."""
    window = verify_witness(provenance,plan,members,trusted_plan_sha256,witness_statement,witness_signature,now=now)
    records = retrieve_verified_contents(provenance,members,producer_statement,producer_signature,token,now=now)
    _check(type(records) is tuple and len(records)==len(members), "invalid verified records")
    expected = {m.name:m for m in members}
    data = {}
    for record in records:
        _check(record.name in expected and record.name not in data, "unexpected verified record")
        member = expected[record.name]
        _check(type(record.data) is bytes and len(record.data)==member.size
               and record.sha256==member.sha256 and digest(record.data)==member.sha256,
               "verified member identity mismatch")
        data[record.name]=record.data
    _check(set(data)==set(expected), "incomplete verified record inventory")
    execution = parse(data["execution.json"])
    _check(set(execution)=={"contract","kind","source_commit","source_tree","workflow_sha256",
                            "toolchain_sha256","exits"}
           and execution["contract"]=="pf-release-qualification-execution-v1"
           and execution["kind"]==plan.kind and execution["source_commit"]==provenance.run.commit
           and execution["source_tree"]==plan.source_tree and execution["workflow_sha256"]==plan.workflow_sha256
           and execution["toolchain_sha256"]==plan.toolchain_sha256 and type(execution["exits"]) is dict,
           "execution identity mismatch")
    exits=execution["exits"]
    if plan.kind=="npm":
        _check(set(exits)==set(NPM_CASES),"missing npm exit records")
        result=adjudicate_npm({p:data["locks/"+p] for p,_ in NPM_CASES.values()},
                              dict(plan.expected),
                              {case:(data["reports/"+case+".json"],exits[case]) for case in NPM_CASES})
    elif plan.kind == "release-artifacts":
        _check(set(exits)=={"execution"} and type(exits["execution"]) is int
               and exits["execution"]==0, "release artifact collection failed")
        result={"deliverables":[{"name":name,"size":len(data[name]),"sha256":digest(data[name])}
                                for name in sorted(dict(plan.expected))]}
    else:
        _check(set(exits)=={"execution"},"missing execution status")
        if plan.kind=="rust-libtest":
            result=adjudicate_libtest(data["execution.log"],dict(plan.expected)["tests"],exits["execution"])
        elif plan.kind=="go-test-json":
            result=adjudicate_go_test(data["execution.log"],dict(plan.expected),exits["execution"],window=window)
        else:
            result=adjudicate_lean_axioms(data["execution.log"],dict(plan.expected),exits["execution"])
    return {"kind":plan.kind,"plan_sha256":trusted_plan_sha256,"result":result}


def adjudicate_source_bound(source, provenance, plan, members, trusted_plan_sha256,
                            producer_statement, producer_signature, witness_statement,
                            witness_signature, token, *, now):
    """Compose provider source identity with two-authority semantic evidence.

    The caller supplies the independently pinned SourcePolicy and plan digest.
    This is a partial qualification result, never a publication decision.
    """
    _check(type(source) is SourcePolicy, "independent source policy required")
    source.validate()
    witness_bindings(provenance,plan,members,trusted_plan_sha256)
    run=provenance.run
    _check((source.repository,source.repository_id,source.release_tag,source.commit,
            source.tree,source.workflow_path,source.workflow_sha256)==
           (run.repository,run.repository_id,provenance.release_tag,run.commit,
            plan.source_tree,run.workflow_path,plan.workflow_sha256),
           "source and collector policies disagree")
    # Authenticate the independently provisioned collector before any network I/O.
    verify_witness(provenance,plan,members,trusted_plan_sha256,witness_statement,witness_signature,now=now)
    binding=retrieve_source(source,token)
    result=adjudicate(provenance,plan,members,trusted_plan_sha256,producer_statement,
                      producer_signature,witness_statement,witness_signature,token,now=now)
    # Detect observable tag drift during evidence retrieval. Protected tags and
    # atomic publication must still be enforced outside this verifier.
    _check(retrieve_source(source,token)==binding,"release source changed during adjudication")
    return {"source":binding,"qualification":result}
