// SPDX-License-Identifier: Apache-2.0
//! Bounded local approval transport. The broker separately verifies the
//! signed envelope and all plan bindings before installing an approval.
use anyhow::{ensure, Context, Result};
use std::{path::PathBuf, time::Duration};
use tokio::{io::{AsyncReadExt, AsyncWriteExt}, net::UnixStream, time::timeout};

#[derive(Clone)]
pub struct ApprovalSocket {
    path: PathBuf,
    issuer_uid: u32,
}

impl ApprovalSocket {
    pub fn new(path: PathBuf, issuer_uid: u32) -> Result<Self> {
        ensure!(path.is_absolute() && issuer_uid != 0, "invalid issuer socket authority");
        Ok(Self { path, issuer_uid })
    }

    pub fn from_env() -> Result<Self> {
        let path = std::env::var_os("PF_KERNEL_APPROVAL_SOCKET").context("issuer socket required")?;
        let uid = std::env::var("PF_KERNEL_APPROVAL_UID").context("issuer UID required")?.parse()?;
        Self::new(path.into(), uid)
    }

    pub async fn request(&self, plan: &[u8]) -> Result<Vec<u8>> {
        ensure!(!plan.is_empty() && plan.len() <= crate::signed_approval::MAX_PLAN,
                "invalid approval request size");
        timeout(Duration::from_secs(10), async {
            let mut stream = UnixStream::connect(&self.path).await.context("issuer unavailable")?;
            ensure!(stream.peer_cred()?.uid() == self.issuer_uid, "issuer peer mismatch");
            stream.write_all(&(plan.len() as u32).to_be_bytes()).await?;
            stream.write_all(plan).await?;
            stream.shutdown().await?;
            let n = stream.read_u32().await? as usize;
            ensure!(n > 0 && n <= crate::signed_approval::MAX_RESPONSE, "invalid approval response size");
            let mut response = vec![0; n];
            stream.read_exact(&mut response).await?;
            let mut extra = [0_u8; 1];
            ensure!(stream.read(&mut extra).await? == 0, "trailing approval response bytes");
            Ok(response)
        }).await.context("issuer exchange timed out")?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{signed_approval::Authority, ToolBroker};
    use std::{fs, os::unix::fs::{DirBuilderExt, OpenOptionsExt}};

    struct Store(PathBuf);
    const ID: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    impl Store {
        fn new() -> Self {
            let root = std::env::temp_dir().join(format!("pf-socket-broker-{}", uuid::Uuid::new_v4()));
            fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
            let store = Self(root);
            for (name, data) in [("identity", format!("{ID}\n")), ("writer.lock", String::new())] {
                use std::io::Write;
                let mut f = fs::OpenOptions::new().write(true).create_new(true).mode(0o600)
                    .open(store.0.join(name)).unwrap();
                f.write_all(data.as_bytes()).unwrap();
                f.sync_all().unwrap();
            }
            fs::File::open(&store.0).unwrap().sync_all().unwrap();
            store
        }
    }
    impl Drop for Store {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }

    #[tokio::test]
    #[ignore = "requires actual Go issuer test process and provisioned public authority"]
    async fn actual_go_issuer_broker_transport() {
        let fixture = PathBuf::from(std::env::var_os("PF_GO_APPROVAL_FIXTURE").unwrap());
        let raw = fs::read(fixture.join("plan.json")).unwrap();
        let meta: serde_json::Value = serde_json::from_slice(&fs::read(fixture.join("public.json")).unwrap()).unwrap();
        let field = |key: &str| meta[key].as_str().unwrap().to_string();
        let authority = Authority::new(&field("public"), field("deployment"), field("policy"),
                                       field("tenant"), field("subject")).unwrap();
        let socket = ApprovalSocket::from_env().unwrap();
        let wrong = ApprovalSocket::new(socket.path.clone(), socket.issuer_uid.checked_add(1).unwrap()).unwrap();
        assert!(wrong.request(&raw).await.is_err());
        // The real server intentionally provisions a different broker UID
        // for this connection, while the client pins the correct issuer.
        assert!(socket.request(&raw).await.is_err());
        let mut changed = raw.clone();
        changed.push(b' ');
        assert!(socket.request(&changed).await.is_err());
        // Exact expected server dispositions are checked independently by Go.
        for packet in [
            0_u32.to_be_bytes().to_vec(),
            ((crate::signed_approval::MAX_PLAN + 1) as u32).to_be_bytes().to_vec(),
            [4_u32.to_be_bytes().as_slice(), b"x"].concat(),
            [1_u32.to_be_bytes().as_slice(), b"xy"].concat(),
        ] {
            timeout(Duration::from_secs(5), async {
                let mut stream = UnixStream::connect(&socket.path).await.unwrap();
                assert_eq!(stream.peer_cred().unwrap().uid(), socket.issuer_uid);
                let _ = stream.write_all(&packet).await;
                let _ = stream.shutdown().await;
                let mut byte = [0_u8; 1];
                match stream.read(&mut byte).await {
                    Ok(0) | Err(_) => (),
                    Ok(_) => panic!("invalid request received response bytes"),
                }
            }).await.unwrap();
        }
        let store = Store::new();
        let mut broker = ToolBroker::open(String::new(), &store.0, ID).unwrap();
        broker.approval_authority = Some(authority.clone());
        broker.approval_socket = Some(socket.clone());
        let submitted = std::str::from_utf8(&raw).unwrap();
        let (result, package) = broker.submit_plan_with_approval(submitted).await.unwrap();
        assert!(result.valid && result.approved_steps.len() == 1);
        let output = fixture.join("broker-approval.json");
        crate::approval_handoff::publish(&output, &package.unwrap()).unwrap();
        let package: serde_json::Value = serde_json::from_slice(&fs::read(&output).unwrap()).unwrap();
        use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
        assert_eq!(package["public"], meta["public"]);
        assert_eq!(URL_SAFE_NO_PAD.decode(package["plan"].as_str().unwrap()).unwrap(), raw);
        let envelope = serde_json::to_vec(&package["envelope"]).unwrap();
        let now = crate::signed_approval::wall_now().unwrap();
        assert!(authority.verify(&envelope, &raw, meta["started"].as_u64().unwrap(), now).unwrap().0.valid);
        assert_eq!(result.approved_steps[0].tool, "snapshot");
        assert!(broker.plans.read().await.get("plan").unwrap().is_some());
        assert!(broker.submit_plan(submitted).await.is_err());
        drop(broker);
        let mut reopened = ToolBroker::open(String::new(), &store.0, ID).unwrap();
        reopened.approval_authority = Some(authority);
        reopened.approval_socket = Some(socket);
        assert!(reopened.submit_plan(submitted).await.is_err());
        assert!(reopened.plans.read().await.values().all(Option::is_none));
    }
}
