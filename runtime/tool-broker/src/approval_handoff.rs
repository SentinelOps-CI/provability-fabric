// SPDX-License-Identifier: Apache-2.0
//! Durable, exclusive publication of a verified snapshot approval package.
//! No effect authorization, recovery, automatic retry or store mutation.
use anyhow::{ensure, Context, Result};
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    os::unix::fs::OpenOptionsExt,
    path::Path,
};

// The protected snapshot reference accepts at most this many canonical
// package bytes. Larger general broker approvals cannot be exported here.
const MAX_PACKAGE: usize = 8192;

pub fn publish(path: &Path, package: &crate::signed_approval::ApprovalPackage) -> Result<()> {
    let raw = serde_json::to_vec(package)?;
    publish_bytes(path, &raw)
}

fn publish_bytes(path: &Path, raw: &[u8]) -> Result<()> {
    ensure!(path.is_absolute() && path.file_name().is_some(), "absolute approval output file required");
    ensure!(!raw.is_empty() && raw.len() <= MAX_PACKAGE, "approval package exceeds snapshot bound");
    let parent = path.parent().context("approval output parent missing")?;
    let metadata = fs::symlink_metadata(parent)?;
    use std::os::unix::fs::MetadataExt;
    ensure!(metadata.is_dir() && metadata.mode() & 0o077 == 0, "private approval output directory required");
    let directory = File::open(parent)?;
    // The operator must protect ancestry and use a separately provisioned
    // local directory; never publish inside the reservation store.
    // Exclusive creation preserves an existing artifact. A partial file on
    // interruption remains ambiguous, and the recipient must reject it.
    let mut file = OpenOptions::new().write(true).create_new(true).mode(0o600)
        .open(path).context("approval output already exists or is unavailable")?;
    file.write_all(raw)?;
    file.sync_all()?;
    directory.sync_all()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};

    struct Directory(std::path::PathBuf);
    impl Directory {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!("pf-handoff-{}", uuid::Uuid::new_v4()));
            fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
            Self(path)
        }
    }
    impl Drop for Directory {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }

    #[test]
    fn exclusive_bounded_publication() {
        let dir = Directory::new();
        let target = dir.0.join("approval.json");
        assert!(publish_bytes(Path::new("relative.json"), b"{}").is_err());
        assert!(publish_bytes(&target, &vec![0; MAX_PACKAGE + 1]).is_err());
        assert!(!target.exists());
        publish_bytes(&target, b"first").unwrap();
        assert_eq!(fs::read(&target).unwrap(), b"first");
        assert_eq!(fs::metadata(&target).unwrap().mode() & 0o777, 0o600);
        assert!(publish_bytes(&target, b"second").is_err());
        assert_eq!(fs::read(&target).unwrap(), b"first");
        let alias = dir.0.join("alias");
        std::os::unix::fs::symlink(&target, &alias).unwrap();
        assert!(publish_bytes(&alias, b"other").is_err());
        assert_eq!(fs::read(&target).unwrap(), b"first");
    }
}
