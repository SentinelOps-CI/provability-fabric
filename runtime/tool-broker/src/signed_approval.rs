// SPDX-License-Identifier: Apache-2.0
//! Narrow single-principal signed approval contract; no effect authorization.
//! Exact signed payload bytes and strict, duplicate-rejecting JSON parsing.
//! Public authority and principal are provisioned outside the submitted plan.
use anyhow::{anyhow, ensure, Context, Result};
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
use serde::{de::{self, MapAccess, SeqAccess, Visitor}, Deserialize, Deserializer};
use serde_json::{Map, Number, Value};
use sha2::{Digest, Sha256};
use std::fmt;

pub const MAX_PLAN: usize = 256 * 1024;
pub const MAX_RESPONSE: usize = 384 * 1024;
const LIFETIME: u64 = 300;

struct Unique(Value);
impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = Unique;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("unambiguous JSON") }
            fn visit_bool<E: de::Error>(self, x: bool) -> std::result::Result<Unique,E> { Ok(Unique(Value::Bool(x))) }
            fn visit_i64<E: de::Error>(self, x: i64) -> std::result::Result<Unique,E> { Ok(Unique(Value::Number(x.into()))) }
            fn visit_u64<E: de::Error>(self, x: u64) -> std::result::Result<Unique,E> { Ok(Unique(Value::Number(x.into()))) }
            fn visit_f64<E: de::Error>(self, x: f64) -> std::result::Result<Unique,E> {
                Number::from_f64(x).map(|n|Unique(Value::Number(n))).ok_or_else(||E::custom("nonfinite number"))
            }
            fn visit_str<E: de::Error>(self, x: &str) -> std::result::Result<Unique,E> { Ok(Unique(Value::String(x.into()))) }
            fn visit_unit<E: de::Error>(self) -> std::result::Result<Unique,E> { Ok(Unique(Value::Null)) }
            fn visit_seq<A: SeqAccess<'de>>(self, mut a: A) -> std::result::Result<Unique,A::Error> {
                let mut rows=Vec::new();
                while let Some(Unique(x))=a.next_element()? { rows.push(x); }
                Ok(Unique(Value::Array(rows)))
            }
            fn visit_map<A: MapAccess<'de>>(self, mut a: A) -> std::result::Result<Unique,A::Error> {
                let mut rows=Map::new();
                while let Some((k,Unique(v)))=a.next_entry::<String,Unique>()? {
                    if rows.insert(k,v).is_some() { return Err(de::Error::custom("duplicate JSON field")); }
                }
                Ok(Unique(Value::Object(rows)))
            }
        }
        d.deserialize_any(V)
    }
}

fn parse(raw: &[u8], max: usize) -> Result<Value> {
    ensure!(!raw.is_empty() && raw.len() <= max, "invalid approval JSON size");
    let Unique(value)=serde_json::from_slice(raw).map_err(|_|anyhow!("ambiguous or malformed approval JSON"))?;
    ensure!(value.is_object(),"approval JSON must be an object");
    Ok(value)
}
fn identifier(s: &str) -> bool {
    !s.is_empty() && s.len() <= 128 && s.bytes().all(|b|b.is_ascii_alphanumeric() || b"_.:-".contains(&b))
}
fn lower_hex(s: &str,n:usize) -> bool {
    s.len()==n && s.bytes().all(|b|b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
fn hash(raw:&[u8])->String { hex::encode(Sha256::digest(raw)) }

#[derive(Clone)]
pub struct Authority {
    public: [u8;32],
    deployment: String,
    policy: String,
    tenant: String,
    subject: String,
}
#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Envelope { payload: String, signature: String }
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claims {
    contract:String, deployment:String, policy_sha256:String,
    tenant:String, subject:String, plan_id:String, plan_sha256:String,
    issued_at:u64, expires_at:u64, decision:crate::KernelDecision,
}
/// Public verification material only. It is not a new trust root or an
/// effect permit; the recipient must independently pin and verify it.
#[derive(serde::Serialize)]
pub struct ApprovalPackage {
    public: String,
    plan: String,
    envelope: Envelope,
}
impl Authority {
    pub fn new(public:&str, deployment:String, policy:String, tenant:String, subject:String)->Result<Self> {
        ensure!(lower_hex(public,64) && lower_hex(&policy,64) &&
            [&deployment,&tenant,&subject].iter().all(|s|identifier(s)), "invalid approval authority configuration");
        let public:[u8;32]=hex::decode(public)?.try_into().map_err(|_|anyhow!("invalid approval key length"))?;
        pf_dsse::verify::validate_kernel_approval_key(&public)?;
        Ok(Self{public,deployment,policy,tenant,subject})
    }
    pub fn from_env()->Result<Self> {
        Self::new(&std::env::var("PF_KERNEL_APPROVAL_PUBLIC_HEX").context("approval public key required")?,
            std::env::var("PF_KERNEL_APPROVAL_DEPLOYMENT").context("approval deployment required")?,
            std::env::var("PF_KERNEL_APPROVAL_POLICY_SHA256").context("approval policy required")?,
            std::env::var("PF_KERNEL_APPROVAL_TENANT").context("approval tenant required")?,
            std::env::var("PF_KERNEL_APPROVAL_SUBJECT").context("approval subject required")?)
    }
    /// The demo broker is explicitly single-principal. Caller-supplied
    /// subject/tenant cannot establish identity; these must match local policy.
    pub fn check_submission(&self, raw:&[u8])->Result<String> {
        let plan=parse(raw,MAX_PLAN)?;
        let id=plan.get("plan_id").and_then(Value::as_str).context("plan ID required")?;
        ensure!(identifier(id) && plan.get("tenant").and_then(Value::as_str)==Some(self.tenant.as_str())
            && !plan.as_object().unwrap().contains_key("tenant_id")
            && plan.get("subject").and_then(|s|s.get("id")).and_then(Value::as_str)==Some(self.subject.as_str()),
            "submission principal or identity mismatch");
        let steps=plan.get("steps").and_then(Value::as_array).context("steps required")?;
        ensure!(!steps.is_empty() && steps.len()<=128,"invalid submission population");
        Ok(id.to_string())
    }
    pub fn verify(&self,raw:&[u8],submitted:&[u8],started:u64,now:u64)->Result<(crate::KernelDecision,u64)> {
        let id=self.check_submission(submitted)?;
        let envelope:Envelope=serde_json::from_value(parse(raw,MAX_RESPONSE)?)
            .map_err(|_|anyhow!("invalid approval envelope"))?;
        ensure!(lower_hex(&envelope.signature,128),"invalid approval signature encoding");
        let payload=URL_SAFE_NO_PAD.decode(envelope.payload.as_bytes()).map_err(|_|anyhow!("invalid approval payload encoding"))?;
        ensure!(payload.len()<=MAX_PLAN && URL_SAFE_NO_PAD.encode(&payload)==envelope.payload,"noncanonical approval payload");
        let signature:[u8;64]=hex::decode(&envelope.signature)?.try_into().map_err(|_|anyhow!("invalid approval signature length"))?;
        pf_dsse::verify::verify_kernel_approval_signature(&self.public,&payload,&signature)?;
        let claims:Claims=serde_json::from_value(parse(&payload,MAX_PLAN)?)
            .map_err(|_|anyhow!("invalid signed approval fields"))?;
        ensure!(claims.contract=="pf-kernel-approval-v1" && claims.deployment==self.deployment &&
            claims.policy_sha256==self.policy && claims.tenant==self.tenant && claims.subject==self.subject &&
            claims.plan_id==id && claims.plan_sha256==hash(submitted),"signed approval binding mismatch");
        ensure!(started<=claims.issued_at && claims.issued_at<=now && now<claims.expires_at &&
            claims.expires_at-claims.issued_at<=LIFETIME,"signed approval expired or not current");
        if claims.decision.valid {
            crate::ToolBroker::validate_approved_steps(std::str::from_utf8(submitted)?,&claims.decision.approved_steps)?;
            ensure!(claims.decision.approved_steps.iter().all(|s|s.receipts.as_ref().is_none_or(|rs|
                rs.iter().all(|r|r.tenant==self.tenant && r.subject_id==self.subject))),"receipt principal mismatch");
        } else {
            ensure!(claims.decision.approved_steps.is_empty(),"denial contains approved steps");
        }
        Ok((claims.decision,claims.expires_at))
    }

    pub fn verify_and_package(&self, raw: &[u8], submitted: &[u8], started: u64, now: u64)
        -> Result<(crate::KernelDecision, u64, Option<ApprovalPackage>)> {
        let (decision, expiry) = self.verify(raw, submitted, started, now)?;
        let package = if decision.valid {
            Some(ApprovalPackage {
                public: hex::encode(self.public),
                plan: URL_SAFE_NO_PAD.encode(submitted),
                envelope: serde_json::from_value(parse(raw, MAX_RESPONSE)?)?,
            })
        } else {
            None
        };
        Ok((decision, expiry, package))
    }
}
pub fn wall_now()->Result<u64> {
    Ok(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs,path::PathBuf,process::Command};
    const PLAN:&[u8]=br#"{"plan_id":"p","tenant":"t","subject":{"id":"s"},"steps":[{"tool":"snapshot","args":{"resource":"document"}}]}"#;
    struct Fixture(PathBuf);
    impl Fixture {
        fn new()->Self {
            let p=std::env::temp_dir().join(format!("pf-approval-{}",uuid::Uuid::new_v4()));
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(&p).unwrap();
            let f=Self(p);
            f.run(&["genpkey","-algorithm","ED25519","-out","private.pem"]);
            f
        }
        fn run(&self,args:&[&str])->Vec<u8>{
            let o=Command::new("openssl").args(args).current_dir(&self.0).output().unwrap();
            assert!(o.status.success(),"openssl fixture failed");
            o.stdout
        }
        fn authority(&self)->Authority {
            let der=self.run(&["pkey","-in","private.pem","-pubout","-outform","DER"]);
            Authority::new(&hex::encode(&der[der.len()-32..]),"deployment".into(),"a".repeat(64),"t".into(),"s".into()).unwrap()
        }
        fn sign(&self,raw:&[u8])->Vec<u8>{
            let mut message=b"PF-KERNEL-APPROVAL-V1\0".to_vec();message.extend_from_slice(raw);
            fs::write(self.0.join("message"),message).unwrap();
            let sig=self.run(&["pkeyutl","-sign","-rawin","-inkey","private.pem","-in","message"]);
            serde_json::to_vec(&serde_json::json!({"payload":URL_SAFE_NO_PAD.encode(raw),"signature":hex::encode(sig)})).unwrap()
        }
    }
    impl Drop for Fixture {fn drop(&mut self){let _=fs::remove_dir_all(&self.0);}}
    fn claims()->Value{
        serde_json::json!({"contract":"pf-kernel-approval-v1","deployment":"deployment","policy_sha256":"a".repeat(64),
            "tenant":"t","subject":"s","plan_id":"p","plan_sha256":hash(PLAN),"issued_at":100,"expires_at":200,
            "decision":{"valid":true,"reason":"approved","approved_steps":[{"step_index":0,"tool":"snapshot",
            "args":{"resource":"document"},"receipts":null}],"errors":null,"warnings":null}})
    }
    #[test]
    fn independently_signed_approval_and_mutations(){
        let f=Fixture::new();let a=f.authority();
        let good=f.sign(&serde_json::to_vec(&claims()).unwrap());
        assert!(a.verify(&good,PLAN,99,101).unwrap().0.valid);
        for (field,bad) in [("tenant",serde_json::json!("other")),("subject",serde_json::json!("other")),
            ("deployment",serde_json::json!("other")),("policy_sha256",serde_json::json!("b".repeat(64))),
            ("plan_sha256",serde_json::json!("0".repeat(64))),("expires_at",serde_json::json!(401)),
            ("issued_at",serde_json::json!(98)),("plan_id",serde_json::json!("q"))]{
            let mut c=claims();c[field]=bad;
            assert!(a.verify(&f.sign(&serde_json::to_vec(&c).unwrap()),PLAN,99,101).is_err());
        }
        let mut c=claims();c["decision"]["approved_steps"][0]["args"]["resource"]=serde_json::json!("other");
        assert!(a.verify(&f.sign(&serde_json::to_vec(&c).unwrap()),PLAN,99,101).is_err());
        assert!(a.verify(&good,PLAN,99,200).is_err());
        assert!(a.verify(&good,PLAN,101,102).is_err());
        assert!(a.verify(&good,&[PLAN,b" "].concat(),99,101).is_err());
        let other=Fixture::new();assert!(other.authority().verify(&good,PLAN,99,101).is_err());
        let mut envelope:Value=serde_json::from_slice(&good).unwrap();envelope["signature"]=serde_json::json!("0".repeat(128));
        assert!(a.verify(&serde_json::to_vec(&envelope).unwrap(),PLAN,99,101).is_err());
        assert!(a.verify(br#"{"valid":true,"approved_steps":[]}"#,PLAN,99,101).is_err());
        let raw=serde_json::to_string(&claims()).unwrap().replacen("{","{\"tenant\":\"t\",",1);
        assert!(a.verify(&f.sign(raw.as_bytes()),PLAN,99,101).is_err());
    }
    #[test]
    #[ignore = "requires actual Go kernel fixture generated by dedicated native job"]
    fn actual_go_kernel_approval_interoperability() {
        let root=PathBuf::from(std::env::var_os("PF_GO_APPROVAL_FIXTURE").expect("actual Go fixture required"));
        let raw=fs::read(root.join("plan.json")).unwrap();
        let envelope=fs::read(root.join("envelope.json")).unwrap();
        let meta:Value=serde_json::from_slice(&fs::read(root.join("public.json")).unwrap()).unwrap();
        let value=|key:&str|meta[key].as_str().unwrap().to_string();
        let authority=Authority::new(&value("public"),value("deployment"),value("policy"),value("tenant"),value("subject")).unwrap();
        let started=meta["started"].as_u64().unwrap();
        let finished=meta["finished"].as_u64().unwrap();
        let (decision,expiry)=authority.verify(&envelope,&raw,started,finished).unwrap();
        assert!(decision.valid && decision.approved_steps.len()==1 && expiry>finished);
        assert_eq!(decision.approved_steps[0].tool,"snapshot");
        let mut changed=raw.clone();changed.push(b' ');
        assert!(authority.verify(&envelope,&changed,started,finished).is_err());
        assert!(authority.verify(&envelope,&raw,started,expiry).is_err());
    }

    #[test]
    fn submission_rejects_nested_duplicates_and_unbound_principal(){
        let f=Fixture::new();let a=f.authority();
        assert_eq!(a.check_submission(PLAN).unwrap(),"p");
        for raw in [br#"{"plan_id":"p","tenant":"t","subject":{"id":"s","id":"s"},"steps":[{}]}"#.as_slice(),
            br#"{"plan_id":"p","tenant":"t","tenant_id":"t","subject":{"id":"s"},"steps":[{}]}"#.as_slice(),
            br#"{"plan_id":"p","tenant":"t","subject":{"id":"other"},"steps":[{}]}"#.as_slice()] {
            assert!(a.check_submission(raw).is_err());
        }
    }
}
