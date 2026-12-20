// SPDX-License-Identifier: Apache-2.0
//! Conservative, single-writer durable plan-ID consumption on a trusted local
//! Linux filesystem. This is not a durable approval or external-effect log.
//! The operator must provision the private directory, identity and lock file.
//! No deletion, eviction, automatic reset or approval recovery is supported.

use anyhow::{ensure, Context, Result};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    sync::Mutex,
};

const MAX_RESERVATIONS: usize = 65_536;

// The Linux flock belongs to the open file description, not a particular
// descriptor. Concurrent fork/exec or a duplicated descriptor can temporarily
// keep that description alive after the original File closes. Release on
// orderly destruction, including partially constructed store error paths.
// Abrupt process termination still relies on the kernel's descriptor cleanup.
struct ExclusiveWriter(File);

impl ExclusiveWriter {
    fn acquire(file: File) -> Result<Self> {
        file.try_lock().context("reservation store already locked or unavailable")?;
        Ok(Self(file))
    }
}

impl Drop for ExclusiveWriter {
    fn drop(&mut self) {
        // No store operations remain: the final owner is being destroyed.
        // If unlock fails, closing the descriptor is still fail-closed.
        let _ = self.0.unlock();
    }
}

pub struct ReservationStore {
    root: PathBuf,
    directory: File,
    _exclusive: ExclusiveWriter,
    count: Mutex<usize>,
}

fn private_regular(path: &Path, owner: u32) -> Result<()> {
    let m = fs::symlink_metadata(path)?;
    ensure!(m.is_file() && m.uid() == owner && m.mode() & 0o077 == 0
        && m.nlink() == 1, "untrusted reservation file");
    Ok(())
}

impl ReservationStore {
    pub fn open(root: &Path, expected_identity: &str) -> Result<Self> {
        ensure!(expected_identity.len() == 64 &&
            expected_identity.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
            "invalid reservation store identity");
        ensure!(root.is_absolute(), "reservation directory must be absolute");
        let m = fs::symlink_metadata(root)?;
        ensure!(m.is_dir() && m.mode() & 0o077 == 0, "reservation directory must be private");
        let owner = m.uid();
        let directory = File::open(root)?;
        let lock_path = root.join("writer.lock");
        private_regular(&lock_path, owner)?;
        let exclusive = ExclusiveWriter::acquire(
            OpenOptions::new().read(true).write(true).open(lock_path)?
        )?;
        let identity = root.join("identity");
        private_regular(&identity, owner)?;
        let mut raw = Vec::new();
        File::open(identity)?.take(66).read_to_end(&mut raw)?;
        ensure!(raw == format!("{expected_identity}\n").as_bytes(), "reservation store identity mismatch");
        let mut count = 0;
        for entry in fs::read_dir(root)? {
            let entry = entry?;
            let name = entry.file_name().into_string().map_err(|_| anyhow::anyhow!("invalid reservation filename"))?;
            if name == "identity" || name == "writer.lock" { continue; }
            ensure!(name.len() == 64 && name.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
                "unexpected reservation directory entry");
            private_regular(&entry.path(), owner)?;
            // Empty or partial files left by interruption also consume IDs.
            count += 1;
            ensure!(count <= MAX_RESERVATIONS, "reservation capacity exceeded");
        }
        directory.sync_all()?;
        Ok(Self { root: root.to_path_buf(), directory, _exclusive: exclusive, count: Mutex::new(count) })
    }

    /// Synchronize a newly consumed ID before returning authorization to send
    /// the approval request. A failed write never deletes its tombstone.
    pub fn reserve(&self, id: &str, submitted: &[u8]) -> Result<()> {
        ensure!(!id.is_empty() && id.len() <= 128 &&
            id.bytes().all(|b| b.is_ascii_alphanumeric() || b"_.:-".contains(&b)), "invalid plan ID");
        ensure!(!submitted.is_empty() && submitted.len() <= 256 * 1024, "invalid submitted plan size");
        let mut count = self.count.lock().map_err(|_| anyhow::anyhow!("reservation store unavailable"))?;
        ensure!(*count < MAX_RESERVATIONS, "durable reservation capacity exhausted");
        let name = hex::encode(Sha256::digest(id.as_bytes()));
        let path = self.root.join(name);
        let mut file = OpenOptions::new().write(true).create_new(true).mode(0o600)
            .open(path).context("plan ID consumed or reservation unavailable")?;
        *count += 1;
        // Retain only a commitment to the exact submitted bytes, not the plan.
        writeln!(file, "pf-broker-reservation-v1 {}", hex::encode(Sha256::digest(submitted)))?;
        file.sync_all()?;
        self.directory.sync_all()?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::DirBuilderExt;
    use std::process::Command;

    const ID: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            let root = std::env::temp_dir().join(format!("pf-reservations-{}", uuid::Uuid::new_v4()));
            fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
            let mut identity = OpenOptions::new().create_new(true).write(true).mode(0o600).open(root.join("identity")).unwrap();
            writeln!(identity, "{ID}").unwrap();
            identity.sync_all().unwrap();
            OpenOptions::new().create_new(true).write(true).mode(0o600).open(root.join("writer.lock")).unwrap().sync_all().unwrap();
            File::open(&root).unwrap().sync_all().unwrap();
            Self(root)
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) { fs::remove_dir_all(&self.0).unwrap(); }
    }

    #[test]
    fn restart_and_exclusive_writer() {
        let f = Fixture::new();
        let store = ReservationStore::open(&f.0, ID).unwrap();
        assert!(ReservationStore::open(&f.0, ID).is_err());
        store.reserve("plan-a", b"one").unwrap();
        assert!(store.reserve("plan-a", b"different").is_err());
        drop(store);
        let store = ReservationStore::open(&f.0, ID).unwrap();
        assert!(store.reserve("plan-a", b"one").is_err());
        store.reserve("plan-b", b"two").unwrap();
        assert!(ReservationStore::open(&f.0, &"b".repeat(64)).is_err());
        drop(store);
        // Exercise identity refusal after acquisition, not just contention.
        assert!(ReservationStore::open(&f.0, &"b".repeat(64)).is_err());
        assert!(ReservationStore::open(&f.0, ID).is_ok());
    }

    #[test]
    fn orderly_drop_releases_lock_with_live_duplicate_descriptor() {
        let f = Fixture::new();
        let store = ReservationStore::open(&f.0, ID).unwrap();
        store.reserve("consumed", b"original").unwrap();
        // try_clone shares the underlying open file description, as does
        // descriptor inheritance during a concurrent fork/exec interval.
        let inherited = store._exclusive.0.try_clone().unwrap();
        assert!(ReservationStore::open(&f.0, ID).is_err());
        drop(store);
        let reopened = ReservationStore::open(&f.0, ID).unwrap();
        assert!(reopened.reserve("consumed", b"original").is_err());
        assert!(ReservationStore::open(&f.0, ID).is_err());
        drop(inherited);
        assert!(ReservationStore::open(&f.0, ID).is_err());
        drop(reopened);
        assert!(ReservationStore::open(&f.0, ID).is_ok());
    }

    #[test]
    fn interrupted_tombstone_and_identity() {
        let f = Fixture::new();
        let path = f.0.join(hex::encode(Sha256::digest(b"partial")));
        OpenOptions::new().create_new(true).write(true).mode(0o600).open(path).unwrap();
        let store = ReservationStore::open(&f.0, ID).unwrap();
        assert!(store.reserve("partial", b"retry").is_err());
        drop(store);
        assert!(ReservationStore::open(&f.0, &"b".repeat(64)).is_err());
        fs::write(f.0.join("unexpected"), b"bad").unwrap();
        assert!(ReservationStore::open(&f.0, ID).is_err());
    }

    #[test]
    fn concurrent_reservations_are_single_winner() {
        let f = Fixture::new();
        let store = ReservationStore::open(&f.0, ID).unwrap();
        let wins = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..16).map(|_| scope.spawn(|| store.reserve("race", b"plan").is_ok())).collect();
            threads.into_iter().map(|t| if t.join().unwrap() { 1usize } else { 0 }).sum::<usize>()
        });
        assert_eq!(wins, 1);
    }

    #[tokio::test]
    async fn broker_reservation_hook_survives_reopen() {
        let f = Fixture::new();
        let url = "http://127.0.0.1:1".to_string();
        let raw = br#"{"plan_id":"broker-reopen","tenant":"tenant-a","steps":[]}"#;
        let broker = crate::ToolBroker::open(url.clone(), &f.0, ID).unwrap();
        broker.reserve_plan("broker-reopen", raw).await.unwrap();
        assert!(broker.reserve_plan("broker-reopen", raw).await.is_err());
        drop(broker);
        let reopened = crate::ToolBroker::open(url, &f.0, ID).unwrap();
        assert!(reopened.reserve_plan("broker-reopen", raw).await.is_err());
        assert!(reopened.reserve_plan("new-plan", b"new submission").await.is_ok());
        // No kernel request or reconstructed approval is necessary to test this hook.
        let call = crate::ToolCall {tool:"email".to_string(),args:std::collections::HashMap::new(),step_index:Some(0)};
        assert!(reopened.execute_tool(&call, "broker-reopen").await.is_err());
    }

    #[test]
    #[ignore = "invoked only as an abrupt subprocess termination fixture"]
    fn crash_child() {
        let root = std::env::var_os("PF_RESERVATION_CRASH_FIXTURE").expect("fixture root");
        let store = ReservationStore::open(Path::new(&root), ID).unwrap();
        store.reserve("crash", b"submitted").unwrap();
        std::process::exit(73);
    }

    #[test]
    fn abrupt_process_exit_preserves_consumption() {
        let f = Fixture::new();
        let status = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "durable_plan_ids::tests::crash_child", "--ignored", "--nocapture"])
            .env("PF_RESERVATION_CRASH_FIXTURE", &f.0).status().unwrap();
        assert_eq!(status.code(), Some(73));
        let store = ReservationStore::open(&f.0, ID).unwrap();
        assert!(store.reserve("crash", b"submitted").is_err());
    }
}
