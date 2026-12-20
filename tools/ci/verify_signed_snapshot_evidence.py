#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent consumer of disposable issuer/broker/snapshot evidence.

Checks the exact fixture, raw approval, binary identities and all six signatures.
No runtime or test imports. Evidence-supplied public keys establish internal
consistency, not independently authenticated production trust or provenance.
"""
import argparse
import base64
import copy
import hashlib
import json
from pathlib import Path
import re

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.hazmat.primitives.serialization import load_der_public_key
from verify_snapshot_ingress_evidence import (
    canonical, digest, exact, observation, read_report, require, unique, verified,
)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def raw_b64(value):
    require(type(value) is str and re.fullmatch("[A-Za-z0-9_-]+",value) and len(value)<=11000,
            "invalid base64url")
    raw=base64.urlsafe_b64decode(value+"="*((-len(value))%4))
    require(0<len(raw)<=8192 and base64.urlsafe_b64encode(raw).rstrip(b"=").decode()==value,
            "noncanonical or oversized encoded bytes")
    return raw


def obj(raw):
    return json.loads(raw,object_pairs_hook=unique)


def verify_report(report, source, run, attempt, go_sha, broker_sha, expected_producer="actual-go-rust-broker"):
    require(exact(report,{"contract","source","run","attempt","allowed","policy","monitor_config",
        "row_counts","charges","wrong_peer_masks","replay_masks","authority","approval","approval_producer",
        "request","observed_mask","content_sha256","ledger","committed","replay","wrong_peer"}),
        "unexpected signed report inventory")
    require(report["contract"]=="pf-signed-profile-observation-v1"
            and (report["source"],report["run"],report["attempt"])==(source,run,attempt),
            "wrong source or run identity")
    producer=report["approval_producer"]
    fields={"kind","issuer_uid","broker_uid","binary_sha256","broker_sha256",
            "export_sha256","export_bytes","reservation_sha256","plan_sha256","restart_replay_refused"}
    require(expected_producer in ("actual-go-rust-broker","provisioned-go-issuer-rust-broker"),"unknown producer profile")
    if expected_producer=="provisioned-go-issuer-rust-broker":
        fields.add("provisioning_refusals")
    require(exact(producer,fields),"unexpected producer inventory")
    if expected_producer=="provisioned-go-issuer-rust-broker":
        require(producer["provisioning_refusals"]==["wrong_public_pin","unsafe_key_mode"],"missing provisioning refusal observations")
    require(producer["kind"]==expected_producer
            and (producer["issuer_uid"],producer["broker_uid"])==(65520,65521)
            and producer["binary_sha256"]==go_sha and producer["broker_sha256"]==broker_sha
            and producer["restart_replay_refused"] is True,"producer identity mismatch")
    package_raw=raw_b64(producer["export_bytes"])
    approval=report["approval"]
    require(sha(package_raw)==producer["export_sha256"] and obj(package_raw)==approval
            and exact(approval,{"public","plan","envelope"}),"broker export mismatch")
    raw=raw_b64(approval["plan"])
    require(sha(raw)==producer["plan_sha256"]
            and producer["reservation_sha256"]==sha(("pf-broker-reservation-v1 "+sha(raw)+"\n").encode()),
            "reservation commitment mismatch")
    plan=obj(raw)
    envelope=approval["envelope"]
    require(exact(envelope,{"payload","signature"}) and type(envelope["signature"]) is str
            and re.fullmatch("[0-9a-f]{128}",envelope["signature"]),"invalid kernel envelope")
    payload=raw_b64(envelope["payload"])
    claims=obj(payload)
    require(type(approval["public"]) is str and re.fullmatch("[0-9a-f]{64}",approval["public"]),
            "invalid issuer key")
    try:
        Ed25519PublicKey.from_public_bytes(bytes.fromhex(approval["public"])).verify(
            bytes.fromhex(envelope["signature"]),b"PF-KERNEL-APPROVAL-V1\0"+payload)
    except InvalidSignature as exc:
        raise ValueError("invalid kernel signature") from exc
    authority=report["authority"]
    require(exact(authority,{"deployment","grant_public","receipt_public","ledger_public","monitor_public",
        "scope_digest","registry_sha256","resource_map_digest","policy_digest","monitor_config_digest",
        "monitor_evidence_contract","kernel_approval_digest"}),"authority fields mismatch")
    require(authority["deployment"]=="snapshot-isolation" and authority["kernel_approval_digest"]==digest(approval)
            and authority["monitor_evidence_contract"]=="bound-observations-v1","approval authority mismatch")
    keys={}
    raw_keys={approval["public"]}
    for role in ("grant","receipt","monitor","ledger"):
        der=bytes.fromhex(authority[role+"_public"])
        key=load_der_public_key(der)
        require(len(der)==44 and isinstance(key,Ed25519PublicKey),"invalid role public key")
        raw_keys.add(der[-32:].hex())
        keys[role]=key
    require(len(raw_keys)==5,"authority keys not independent")
    fixture_hash=sha(bytes(range(256))*256)
    req={"tenant":"tenant","subject":"alice","resource":"document","operation":"signed-op","sha256":fixture_hash}
    require(report["request"]==req and report["content_sha256"]==fixture_hash,"request fixture mismatch")
    scope=sorted([["tenant","alice",resource,fixture_hash] for resource in
        ("document","unregistered","constrained","wrong-kind","spam","drift","failed-assumption")]
        +[["other-tenant","alice","document",fixture_hash]])
    policy=report["policy"]
    config=report["monitor_config"]
    require(sorted(report["allowed"])==scope and digest(scope)==authority["scope_digest"]
            and digest(policy)==authority["policy_digest"] and digest(config)==authority["monitor_config_digest"],
            "provisioned scope, policy or monitor mismatch")
    facts=[row for row in policy["facts"] if [row[k] for k in ("tenant","subject","resource","sha256")]
            ==[req[k] for k in ("tenant","subject","resource","sha256")]]
    accounts=[row for row in policy["accounts"] if row["tenant"]=="tenant"]
    require(len(facts)==len(accounts)==1 and facts[0]["cost"]==2 and facts[0]["assumption_ok"] is True
            and facts[0]["assumption_epoch"]==accounts[0]["assumption_epoch"]
            and facts[0]["spam_ppm"]<=accounts[0]["spam_limit_ppm"] and accounts[0]["budget"]>=2,
            "fixture policy does not support effect")
    require(exact(claims,{"contract","deployment","policy_sha256","tenant","subject","plan_id","plan_sha256",
            "issued_at","expires_at","decision"}),"unexpected kernel claim fields")
    require(all(claims[k]==v for k,v in {"contract":"pf-kernel-approval-v1","deployment":"snapshot-isolation",
        "policy_sha256":authority["policy_digest"],"tenant":"tenant","subject":"alice","plan_id":"signed-plan",
        "plan_sha256":sha(raw)}.items()),"signed claim binding mismatch")
    issued,expiry=claims["issued_at"],claims["expires_at"]
    require(type(issued) is int and type(expiry) is int and 0<issued<expiry<=issued+300,"invalid approval time")
    args={k:req[k] for k in ("operation","resource","sha256")}
    require(plan["plan_id"]=="signed-plan" and plan["tenant"]=="tenant" and "tenant_id" not in plan
            and plan["subject"]=={"id":"alice","caps":["snapshot"]}
            and plan["allowed_operations"]==["snapshot"] and plan["system_prompt_hash"]=="a"*64
            and plan["input_channels"]["system"]=={"hash":"a"*64,"policy_hash":authority["policy_digest"]}
            and plan["input_channels"]["user"]["quoted"] is True
            and plan["input_channels"]["user"]["content_hash"]=="b"*64
            and all(plan["input_channels"].get(k) in (None,[]) for k in ("retrieved","file")),
            "submitted plan authority mismatch")
    require(len(plan["steps"])==1,"unexpected plan step population")
    step=plan["steps"][0]
    require(step["tool"]=="snapshot" and step["args"]==args and step["caps_required"]==["snapshot"]
            and all(step.get(k) in (None,[]) for k in ("labels_in","labels_out","receipts"))
            and plan["constraints"]["budget"]==2 and plan["constraints"]["pii"] is False
            and plan["constraints"]["dp_epsilon"]==0,"submitted step or cost mismatch")
    decision=claims["decision"]
    require(exact(decision,{"approved_steps","reason","valid","errors","warnings"})
            and decision["valid"] is True and decision["errors"] in (None,[])
            and len(decision["approved_steps"])==1,"invalid approved decision")
    approved=decision["approved_steps"][0]
    require(approved.get("receipts") in (None,[]) and {k:v for k,v in approved.items() if k!="receipts"}
            =={"step_index":0,"tool":"snapshot","args":args},"approved step mismatch")
    require(type(report["observed_mask"]) is int and report["observed_mask"]&33==33
            and report["observed_mask"]&~49==0 and report["wrong_peer_masks"]==report["replay_masks"]=={},
            "effect observation mismatch")
    require(report["row_counts"]=={"coordinator":1,"actuator":1,"ledger":1}
            and report["charges"]==[["tenant","signed-op",2]],"durable population or charges mismatch")
    ledger=report["ledger"]
    require(exact(ledger,{"grant","receipt","cost"}) and type(ledger["cost"]) is int and ledger["cost"]==2,
            "ledger row shape mismatch")
    grant=verified(keys["grant"],b"grant-v1",ledger["grant"])
    require(grant=={"authority":digest(authority),"request":req},"grant mismatch")
    good=report["committed"]
    require(exact(good,{"uid","outcome","content_size","content_sha256"}) and good["uid"]==65529
            and good["content_size"]==65536 and good["content_sha256"]==fixture_hash,"workload content mismatch")
    proof=good["outcome"]["commitment"]
    require(exact(proof,{"receipt","coordinator_observation","ack"}) and proof["receipt"]==ledger["receipt"],
            "workload and ledger receipt mismatch")
    receipt=verified(keys["receipt"],b"receipt-v1",proof["receipt"])
    require(exact(receipt,{"grant_digest","sha256","size","status","actuator_observation"})
            and receipt["grant_digest"]==digest(grant) and receipt["sha256"]==fixture_hash
            and receipt["size"]==65536 and receipt["status"]=="snapshot_committed","receipt binding mismatch")
    nonces=set()
    co=observation(keys["monitor"],authority,grant,"coordinator",proof["coordinator_observation"],config,nonces)
    ac=observation(keys["monitor"],authority,grant,"actuator",receipt["actuator_observation"],config,nonces)
    require(issued<=co["issued_at"]<=ac["issued_at"]<expiry,"approval and observation chronology mismatch")
    ack=verified(keys["ledger"],b"ledger-ack-v1",proof["ack"])
    require(ack=={"authority":digest(authority),"grant_digest":digest(grant),
        "receipt_digest":digest(proof["receipt"]),"cost":2,"status":"snapshot_ledger_committed",
        "coordinator_observation_digest":digest(proof["coordinator_observation"])},"ledger ack mismatch")
    expected={"contract":"pf-snapshot-ingress-v2","status":"committed","request_digest":digest(req),
              "sha256":fixture_hash,"size":65536,"commitment":proof}
    require(good["outcome"]==expected and report["replay"]==good,"committed or replay result mismatch")
    require(report["wrong_peer"]=={"uid":65528,"content_size":0,"content_sha256":sha(b""),
        "outcome":{"contract":"pf-snapshot-ingress-v2","status":"denied","request_digest":digest(req),
                   "reason":"credential"}},"wrong peer not refused")
    return {"signatures":6,"committed_rows":1,"observed_new_effects":1,"historical_replay":True}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("report")
    for name in ("source","run","attempt","go-binary","broker-binary"):
        parser.add_argument("--"+name,required=True)
    parser.add_argument("--producer",choices=("actual-go-rust-broker","provisioned-go-issuer-rust-broker"),default="actual-go-rust-broker")
    args=parser.parse_args()
    require(re.fullmatch("[0-9a-f]{40}",args.source) and args.run.isdigit() and args.attempt.isdigit(),
            "invalid external run identity")
    report=read_report(args.report)
    external=(args.source,args.run,args.attempt,file_sha(args.go_binary),file_sha(args.broker_binary),args.producer)
    result=verify_report(report,*external)
    mutations=(
        lambda r:r.update(attempt="0"),
        lambda r:r["approval_producer"].update(broker_uid=65520),
        lambda r:r["approval_producer"].update(export_sha256="0"*64),
        lambda r:r["approval_producer"].update(reservation_sha256="0"*64),
        lambda r:r["approval_producer"].update(restart_replay_refused=False),
        lambda r:r["approval_producer"].update(broker_sha256="0"*64),
        lambda r:r["ledger"]["grant"].update(signature="0"*128),
        lambda r:r["committed"]["outcome"]["commitment"]["ack"].update(signature="0"*128),
        lambda r:r.update(observed_mask=0),
        lambda r:r.update(replay_masks={"document":33}),
        lambda r:r["charges"].clear(),
        lambda r:r["wrong_peer"]["outcome"].update(status="committed"),
    )
    if args.producer=="provisioned-go-issuer-rust-broker":
        mutations+=(lambda r:r["approval_producer"].update(provisioning_refusals=[]),)
    for mutate in mutations:
        changed=copy.deepcopy(report)
        mutate(changed)
        try:
            verify_report(changed,*external)
        except (ValueError,TypeError,KeyError,IndexError):
            continue
        raise ValueError("mutation unexpectedly accepted")
    result["rejected_mutations"]=len(mutations)
    print(json.dumps(result,sort_keys=True))
    print("PASS: independently verified disposable broker and snapshot evidence; not production attestation")


if __name__=="__main__":
    main()
