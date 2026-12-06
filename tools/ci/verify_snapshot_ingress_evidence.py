#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent consumer for the disposable ingress evidence contract.

No runtime or test-fixture imports. Exact case plan and an external run
identity are mandatory. Evidence-supplied keys establish consistency, not
external trust or provenance. This is deliberately not a release gate.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import re

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.hazmat.primitives.serialization import load_der_public_key

CONTRACT = "pf-disposable-ingress-observation-v4"
WIRE = "pf-snapshot-ingress-v2"
PREFIX = b"pf-reference-snapshot-"
# (case, status, reason, resource observed, coordinator/actuator/ledger deltas)
PLAN = [
    ("invalid_extra","invalid","request",None,(0,0,0)),
    ("caller_cost","invalid","request",None,(0,0,0)),
    ("wrong_token","denied","credential",None,(0,0,0)),
    ("outsider","denied","credential",None,(0,0,0)),
    ("cross_tenant","denied","credential",None,(0,0,0)),
    ("scope","denied","scope",None,(0,0,0)),
    ("static_spam","denied","static_spam",None,(0,0,0)),
    ("static_assumption","denied","static_assumption",None,(0,0,0)),
    ("unhealthy","denied","live_unhealthy",None,(0,0,0)),
    ("epoch","denied","live_epoch",None,(0,0,0)),
    ("stale","denied","live_stale",None,(0,0,0)),
    ("missing_state","unavailable","unconfirmed",None,(0,0,0)),
    ("first","committed",None,"document",(1,1,1)),
    ("other","committed",None,"document",(1,1,1)),
    ("budget","denied","budget",None,(0,0,0)),
    ("ledger_outage","unavailable","unconfirmed","document",(1,1,0)),
    ("ledger_recovery","committed",None,None,(0,0,1)),
    ("live_rate","denied","live_rate",None,(0,0,0)),
    ("historical_replay","committed",None,None,(0,0,0)),
    ("offline_new","unavailable","unconfirmed",None,(0,0,0)),
]
REQUEST_FIELDS = {"tenant","subject","operation","resource","sha256"}
ID = re.compile(r"[A-Za-z0-9_-]{1,128}\Z")
HEX = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact(obj, fields):
    return type(obj) is dict and set(obj) == set(fields)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",",":"), ensure_ascii=True,
                      allow_nan=False).encode("ascii")


def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def unique(pairs):
    result = {}
    for key,value in pairs:
        require(key not in result,"duplicate JSON field")
        result[key] = value
    return result


def read_report(path):
    with Path(path).open("rb") as stream:
        raw = stream.read(1024*1024+1)
    require(0 < len(raw) <= 1024*1024,"oversized or empty report")
    return json.loads(raw,object_pairs_hook=unique)


def verified(key, domain, envelope):
    require(exact(envelope,{"payload","signature"}),"invalid envelope")
    signature=envelope["signature"]
    require(type(signature) is str and re.fullmatch("[0-9a-f]{128}",signature),"invalid signature encoding")
    try:
        key.verify(bytes.fromhex(signature),PREFIX+domain+b"\0"+canonical(envelope["payload"]))
    except InvalidSignature as exc:
        raise ValueError("invalid evidence signature") from exc
    return envelope["payload"]


def check_request(req, invalid=False):
    if invalid:
        require(type(req) is dict,"invalid-case request not recorded")
        return
    require(exact(req,REQUEST_FIELDS),"invalid request shape")
    require(all(type(req[k]) is str and ID.fullmatch(req[k]) for k in REQUEST_FIELDS-{"sha256"}),"invalid request ID")
    require(type(req["sha256"]) is str and HEX.fullmatch(req["sha256"]),"invalid content digest")


def observation(key,authority,grant,role,env,config,nonces):
    p=verified(key,b"observation-v1",env)
    fields={"authority","grant_digest","role","nonce","config_digest","state_digest",
            "epoch","source_time","issued_at","admitted_count","limit"}
    require(exact(p,fields),"invalid observation shape")
    require(p["authority"]==digest(authority) and p["grant_digest"]==digest(grant)
            and p["role"]==role and p["config_digest"]==digest(config)
            and p["epoch"]==config["epoch"] and p["limit"]==config["limit"],"observation identity mismatch")
    require(all(type(p[k]) is str and HEX.fullmatch(p[k]) for k in ("nonce","state_digest")),"invalid observation digest")
    require(all(type(p[k]) is int for k in ("source_time","issued_at","admitted_count","limit")),"invalid observation quantities")
    require(0<=p["issued_at"]-p["source_time"]<=config["max_age_seconds"]
            and 1<=p["admitted_count"]<=p["limit"],"observation outside pinned limits")
    require(p["nonce"] not in nonces,"duplicate observation challenge")
    nonces.add(p["nonce"])
    return p


def verify_report(report,source,run,attempt):
    require(exact(report,{"contract","source","run_id","run_attempt","authority","cases","committed",
                          "charges","allowed","policy","monitor_config","boundary","direct_access"}),"unexpected report fields")
    require(report["contract"]==CONTRACT and (report["source"],report["run_id"],report["run_attempt"])==(source,run,attempt),"source/run identity mismatch")
    require(report["boundary"]=="actual local Linux workload ingress and loopback TLS PostgreSQL; not general production red-team","incorrect qualification scope")
    # Exact independent inventory of real direct-open negative controls.
    targets = sorted(["source-"+name for name in
                      ("document","unregistered","constrained","wrong-kind","spam","drift","failed-assumption")]
                     + ["grant-key","receipt-key","coordinator-store","actuator-store",
                        "monitor-store","ledger-key","ingress-config"])
    expected_attempts = [(name,mode) for name in targets for mode in ("read","write-open")]
    direct = report["direct_access"]
    require(type(direct) is list and len(direct)==3,"incomplete direct-open population")
    for row,(role,uid) in zip(direct,(("workload",65529),("other",65528),("outsider",65532))):
        require(exact(row,{"role","uid","control_sha256","attempts","observed_masks","before","after"}),
                "unexpected direct-open fields")
        require(row["role"]==role and type(row["uid"]) is int and row["uid"]==uid
                and row["control_sha256"]==hashlib.sha256(b"pf-direct-open-control").hexdigest(),
                "direct-open probe identity or positive control mismatch")
        attempts=row["attempts"]
        require(type(attempts) is list and len(attempts)==len(expected_attempts),
                "missing direct-open attempts")
        for item,(name,mode) in zip(attempts,expected_attempts):
            require(type(item) is list and len(item)==3 and item[:2]==[name,mode]
                    and type(item[2]) is int and item[2] in (1,13),
                    "direct-open was not denied by kernel access control")
        require(row["observed_masks"]=={} and row["before"]==row["after"]==[0,0,0],
                "unexpected independent effect or persistent row transition")
    authority=report["authority"]
    require(exact(authority,{"deployment","grant_public","receipt_public","ledger_public","monitor_public",
                             "scope_digest","registry_sha256","resource_map_digest","policy_digest",
                             "monitor_config_digest","monitor_evidence_contract"}),"authority shape mismatch")
    require(authority["monitor_evidence_contract"]=="bound-observations-v1","wrong evidence contract")
    roles=("grant","receipt","ledger","monitor")
    keys={}
    for role in roles:
        raw=bytes.fromhex(authority[role+"_public"])
        key=load_der_public_key(raw)
        require(len(raw)==44 and isinstance(key,Ed25519PublicKey),"invalid evidence public key")
        keys[role]=key
    require(len({authority[r+"_public"] for r in roles})==4,"non-independent public keys")
    allowed,policy,config=report["allowed"],report["policy"],report["monitor_config"]
    require(digest(sorted(allowed))==authority["scope_digest"] and digest(policy)==authority["policy_digest"]
            and digest(config)==authority["monitor_config_digest"],"provisioned configuration mismatch")
    require(config=={"epoch":"live-epoch-1","max_age_seconds":60,"window_seconds":3600,"limit":2},"unexpected fixture monitor configuration")
    require(type(report["cases"]) is list and len(report["cases"])==len(PLAN),"incomplete case plan")
    counts=(0,0,0)
    requests={}
    fixture_content=bytes(range(256))*256
    fixture_hash=hashlib.sha256(fixture_content).hexdigest()
    empty_hash=hashlib.sha256(b"").hexdigest()
    expected_scope=sorted([["tenant","alice",r,fixture_hash] for r in ("document","unregistered","constrained","wrong-kind","spam","drift","failed-assumption")]+[["other-tenant","alice","document",fixture_hash]])
    require(sorted(allowed)==expected_scope,"fixture scope differs from independent plan")
    nonces=set()
    for case,(name,status,reason,resource,delta) in zip(report["cases"],PLAN):
        require(exact(case,{"case","request","outcome","observed_masks","before","after","client","extra_fields"}),"invalid case fields")
        require(case["case"]==name,"case order/identity mismatch")
        req=case["request"]
        check_request(req,status=="invalid")
        expected_request={"tenant":"other-tenant" if name in ("cross_tenant","other","budget") else "tenant",
                          "subject":"alice","operation":{"ledger_outage":"second","ledger_recovery":"second","historical_replay":"first"}.get(name,name),
                          "resource":{"scope":"absent","static_spam":"spam","static_assumption":"drift"}.get(name,"document"),
                          "sha256":fixture_hash}
        if name=="caller_cost":
            expected_request["usd_amount"]=-1
        require(canonical(req)==canonical(expected_request),"request does not instantiate planned case: "+name)
        require(case["extra_fields"]==(["cost"] if name=="invalid_extra" else []),"wrong extra envelope fields")
        uid=65532 if name=="outsider" else 65528 if name in ("other","budget") else 65529
        client=case["client"]
        require(exact(client,{"uid","size","sha256"}) and type(client["uid"]) is int and client["uid"]==uid
                and type(client["size"]) is int and client["size"]==(len(fixture_content) if status=="committed" else 0)
                and client["sha256"]==(fixture_hash if status=="committed" else empty_hash),
                "workload effect observation mismatch: "+name)
        outcome=case["outcome"]
        expected={"contract":WIRE,"status":status,"request_digest":None if status=="invalid" else digest(req)}
        if status=="committed":
            proof=outcome.get("commitment")
            require(exact(proof,{"receipt","coordinator_observation","ack"}),"missing workload commitment")
            expected|={"sha256":req["sha256"],"size":65536,"commitment":proof}
        elif reason is not None:
            expected["reason"]=reason
        if reason and reason.startswith("live_"):
            proof=outcome.get("monitor_refusal")
            p=verified(keys["monitor"],b"monitor-refusal-v1",proof)
            grant={"authority":digest(authority),"request":req}
            require(exact(p,{"status","authority","grant_digest","role","nonce","config_digest","reason","issued_at"}),"invalid refusal shape")
            require(p["status"]=="refused" and p["authority"]==digest(authority)
                    and p["grant_digest"]==digest(grant) and p["role"]=="coordinator"
                    and p["config_digest"]==digest(config) and p["reason"]==reason
                    and type(p["issued_at"]) is int and type(p["nonce"]) is str and HEX.fullmatch(p["nonce"])
                    and p["nonce"] not in nonces,"unrelated refusal evidence")
            nonces.add(p["nonce"])
            expected["monitor_refusal"]=proof
        require(outcome==expected,"outcome mismatch: "+name)
        mask=case["observed_masks"]
        require(type(mask) is dict and set(mask)==({resource} if resource else set()),"effect observation mismatch: "+name)
        if resource:
            require(type(mask[resource]) is int and mask[resource]&33==33 and mask[resource]&~49==0,"invalid inode access masks")
        fields=("coordinator","actuator","ledger")
        require(case["before"]==dict(zip(fields,counts)),"inconsistent prior row counts")
        counts=tuple(a+b for a,b in zip(counts,delta))
        require(case["after"]==dict(zip(fields,counts)),"inconsistent committed row transition")
        requests[name]=req
    require(counts==(3,3,3),"final row counts mismatch")
    require(requests["ledger_outage"]==requests["ledger_recovery"] and requests["first"]==requests["historical_replay"],"recovery request mismatch")
    expected_rows={(requests[n]["tenant"],requests[n]["operation"]):requests[n] for n in ("first","other","ledger_recovery")}
    require(len(expected_rows)==3 and len(report["committed"])==3,"commitment coverage mismatch")
    observed_rows={}
    for row in report["committed"]:
        require(exact(row,{"tenant","operation","grant","receipt","coordinator_observation","ack","cost"}),"commitment fields")
        identity=(row["tenant"],row["operation"])
        require(identity in expected_rows and identity not in observed_rows,"unexpected/duplicate committed operation")
        req=expected_rows[identity]
        scope=[req[k] for k in ("tenant","subject","resource","sha256")]
        require(scope in allowed,"committed request outside pinned scope")
        grant=verified(keys["grant"],b"grant-v1",row["grant"])
        require(grant=={"authority":digest(authority),"request":req},"grant binding mismatch")
        receipt=verified(keys["receipt"],b"receipt-v1",row["receipt"])
        require(exact(receipt,{"grant_digest","sha256","size","status","actuator_observation"})
                and receipt["grant_digest"]==digest(grant) and receipt["sha256"]==req["sha256"]
                and type(receipt["size"]) is int and receipt["size"]==65536
                and receipt["status"]=="snapshot_committed","receipt binding mismatch")
        co=observation(keys["monitor"],authority,grant,"coordinator",row["coordinator_observation"],config,nonces)
        ac=observation(keys["monitor"],authority,grant,"actuator",receipt["actuator_observation"],config,nonces)
        require(co["issued_at"]<=ac["issued_at"],"observation order mismatch")
        facts=[f for f in policy["facts"] if [f[k] for k in ("tenant","subject","resource","sha256")]==scope]
        accounts=[a for a in policy["accounts"] if a["tenant"]==identity[0]]
        require(len(facts)==len(accounts)==1,"ambiguous policy facts")
        fact,account=facts[0],accounts[0]
        cost=row["cost"]
        require(type(cost) is int and cost==fact["cost"]==2 and fact["assumption_ok"] is True
                and fact["assumption_epoch"]==account["assumption_epoch"]
                and fact["spam_ppm"]<=account["spam_limit_ppm"],"committed policy mismatch")
        ack=verified(keys["ledger"],b"ledger-ack-v1",row["ack"])
        require(ack=={"authority":digest(authority),"grant_digest":digest(grant),
                      "receipt_digest":digest(row["receipt"]),"cost":cost,
                      "status":"snapshot_ledger_committed",
                      "coordinator_observation_digest":digest(row["coordinator_observation"])},"ledger acknowledgment mismatch")
        observed_rows[identity]=cost
        for case in report["cases"]:
            request=case["request"]
            if case["outcome"]["status"]=="committed" and (request["tenant"],request["operation"])==identity:
                require(case["outcome"]["commitment"]=={k:row[k] for k in ("receipt","coordinator_observation","ack")},
                        "workload proof differs from independently verified persistent evidence")
    expected_charges=[[*k,v] for k,v in sorted(observed_rows.items())]
    require(sorted(report["charges"])==expected_charges,"charge reconciliation mismatch")
    for account in policy["accounts"]:
        require(sum(cost for (tenant,_),cost in observed_rows.items() if tenant==account["tenant"])<=account["budget"],"budget violation")
    return {"cases":len(PLAN),"committed_operations":len(observed_rows),"live_refusal_signatures":4,
            "commitment_signatures":5*len(observed_rows),"final_rows":counts,
            "direct_open_attempts":3*len(expected_attempts)}


def mutation_controls(report,source,run,attempt):
    def rejected(change):
        candidate=copy.deepcopy(report)
        change(candidate)
        try:
            verify_report(candidate,source,run,attempt)
        except (ValueError,KeyError,TypeError,IndexError):
            return
        raise ValueError("mutation unexpectedly accepted")
    rejected(lambda r:r["cases"].pop())
    rejected(lambda r:r["cases"][15]["outcome"].update(status="denied"))
    rejected(lambda r:r["cases"][8]["outcome"]["monitor_refusal"].update(signature="0"*128))
    rejected(lambda r:r["committed"][0]["receipt"].update(signature="0"*128))
    rejected(lambda r:r["committed"][0]["coordinator_observation"]["payload"].update(role="actuator"))
    rejected(lambda r:r["committed"][0]["ack"]["payload"].update(cost=3))
    rejected(lambda r:r["cases"][12]["observed_masks"].clear())
    rejected(lambda r:r["charges"].pop())
    rejected(lambda r:r.update(run_id="0"))
    rejected(lambda r:r["direct_access"][0]["attempts"].pop())
    rejected(lambda r:r["direct_access"][1]["attempts"][0].__setitem__(2,0))
    rejected(lambda r:r["direct_access"][2].update(control_sha256="0"*64))
    rejected(lambda r:r["direct_access"][0].update(observed_masks={"document":33}))
    rejected(lambda r:r["cases"][4]["request"].update(tenant="tenant"))
    rejected(lambda r:r["cases"][12]["client"].update(sha256="0"*64))
    rejected(lambda r:r["cases"][2]["client"].update(size=1))
    rejected(lambda r:r["cases"][3]["client"].update(uid=65529))
    rejected(lambda r:r["cases"][0].update(extra_fields=[]))
    rejected(lambda r:r.update(boundary="production qualified"))
    rejected(lambda r:r["cases"][12]["outcome"]["commitment"]["ack"].update(signature="0"*128))
    rejected(lambda r:r["cases"][13]["outcome"].update(commitment=r["cases"][12]["outcome"]["commitment"]))
    rejected(lambda r:r["cases"][18]["outcome"].pop("commitment"))
    return 22


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("report")
    parser.add_argument("--source",required=True)
    parser.add_argument("--run",required=True)
    parser.add_argument("--attempt",required=True)
    parser.add_argument("--mutation-controls",action="store_true")
    args=parser.parse_args()
    require(re.fullmatch("[0-9a-f]{40}",args.source) and args.run.isdigit() and args.attempt.isdigit(),"invalid external identity")
    report=read_report(args.report)
    result=verify_report(report,args.source,args.run,args.attempt)
    if args.mutation_controls:
        result["rejected_mutations"]=mutation_controls(report,args.source,args.run,args.attempt)
    print(json.dumps(result,sort_keys=True))
    print("PASS: independent disposable ingress evidence consistency; no production trust-root claim")


if __name__=="__main__":
    main()
