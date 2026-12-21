/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::error::Error;
use std::fs::{File, Metadata};
use std::io::Read;
use std::path::{Component, Path};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::time::{Duration, Instant};

/// Resource mapping for file-read operations
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileReadResource {
    pub doc_id: String,          // Document ID (file path)
    pub field_path: Vec<String>, // Field path for structured data
    pub merkle_root: String,     // Merkle root for witness validation
    pub field_commit: String,    // Field commit hash
    pub label: String,           // Information flow control label
    pub content_type: String,    // Expected content type (json, text, binary)
}

/// Witness for file-read operations
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileReadWitness {
    pub merkle_path: Vec<String>,    // Merkle path from root to field
    pub sibling_hashes: Vec<String>, // Sibling hashes for path verification
    pub field_commit: String,        // Field commit hash
    pub timestamp: u64,              // Witness timestamp
    pub signature: String,           // Cryptographic signature
    pub file_hash: String,           // Hash of the entire file
}

/// Effect signature for file-read operations
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileReadEffect {
    pub allowed_paths: Vec<String>,
    pub max_file_size: usize,
    pub allowed_extensions: Vec<String>,
    pub read_only: bool,
    pub max_read_operations: u32,
    pub timeout_ms: u32,
    pub checksum_verification: bool,
    pub symlink_following: bool,
    pub resource_mapping: Option<FileReadResource>, // Optional resource mapping
    pub witness_required: bool,                     // Whether witness is required
    pub high_assurance_mode: bool,                  // High-assurance mode for IFC
}

impl Default for FileReadEffect {
    fn default() -> Self {
        Self {
            allowed_paths: vec!["/tmp".to_string(), "/var/log".to_string()],
            max_file_size: 100 * 1024 * 1024, // 100MB max
            allowed_extensions: vec!["txt".to_string(), "log".to_string(), "json".to_string()],
            read_only: true,
            max_read_operations: 1000,
            timeout_ms: 30000, // 30 second timeout
            checksum_verification: true,
            symlink_following: false, // Security: don't follow symlinks by default
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        }
    }
}

/// File read response with security metadata and witness validation
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileReadResponse {
    pub content: Vec<u8>,
    pub file_size: u64,
    pub checksum: String,
    pub file_metadata: FileMetadata,
    pub read_time_ms: u64,
    pub security_metadata: SecurityMetadata,
    pub witness_validation: WitnessValidationResult,
    pub resource_access: ResourceAccessResult,
}

/// File metadata for audit and compliance
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileMetadata {
    pub path: String,
    pub inode: u64,
    pub device: u64,
    pub permissions: u32,
    pub owner: u32,
    pub group: u32,
    pub created: Option<u64>,
    pub modified: Option<u64>,
    pub accessed: Option<u64>,
}

/// Security metadata for audit and compliance
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityMetadata {
    pub path_resolved: String,
    pub symlink_count: u32,
    pub hardlink_count: u32,
    pub mount_point: Option<String>,
    pub filesystem_type: Option<String>,
    pub read_timestamp: u64,
    pub access_pattern: String,
}

/// Witness validation result
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WitnessValidationResult {
    pub valid: bool,
    pub merkle_path_verified: bool,
    pub field_commit_verified: bool,
    pub timestamp_valid: bool,
    pub signature_valid: bool,
    pub file_hash_verified: bool,
    pub error_message: Option<String>,
}

/// Resource access result for IFC
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ResourceAccessResult {
    pub access_granted: bool,
    pub label_derivation_ok: bool,
    pub declass_rule_applied: Option<String>,
    pub flow_violation: Option<String>,
    pub permitted_fields: Vec<String>,
    pub content_type_verified: bool,
}

/// File-read adapter with security enforcement and witness validation
pub struct FileReadAdapter {
    effect_signature: FileReadEffect,
    read_count: u32,
    last_read_time: Option<Instant>,
    read_history: HashMap<String, u32>,
}

impl FileReadAdapter {
    /// Create new file-read adapter with effect signature
    pub fn new(effect_signature: FileReadEffect) -> Result<Self, Box<dyn Error>> {
        // Validate effect signature
        Self::validate_effect_signature(&effect_signature)?;

        Ok(Self {
            effect_signature,
            read_count: 0,
            last_read_time: None,
            read_history: HashMap::new(),
        })
    }

    /// Validate effect signature for security compliance
    fn validate_effect_signature(effect: &FileReadEffect) -> Result<(), Box<dyn Error>> {
        // Validate allowed paths
        if effect.allowed_paths.is_empty() {
            return Err("No allowed paths specified".into());
        }

        // Validate file size limit
        if effect.max_file_size == 0 || effect.max_file_size > 1024 * 1024 * 1024 {
            // Max 1GB
            return Err("Invalid file size limit".into());
        }

        // Validate timeout
        if effect.timeout_ms == 0 || effect.timeout_ms > 300000 {
            // Max 5 minutes
            return Err("Invalid timeout value".into());
        }

        // Validate read operations limit
        if effect.max_read_operations == 0 || effect.max_read_operations > 10000 {
            return Err("Invalid read operations limit".into());
        }

        // Validate resource mapping if provided
        if let Some(ref resource) = effect.resource_mapping {
            if resource.doc_id.is_empty() || resource.merkle_root.is_empty() {
                return Err("Invalid resource mapping: missing doc_id or merkle_root".into());
            }
        }

        Ok(())
    }

    /// Execute file read operation with security enforcement and witness validation
    pub fn execute(
        &mut self,
        file_path: &str,
        witness: Option<&FileReadWitness>,
    ) -> Result<FileReadResponse, Box<dyn Error>> {
        let start_time = Instant::now();

        // The legacy witness/IFC routines are illustrative, not verified.
        // Refuse these modes before any file is opened.
        if self.effect_signature.witness_required || self.effect_signature.high_assurance_mode
            || self.effect_signature.resource_mapping.is_some() || witness.is_some() {
            return Err("Verified witness and IFC adapter unavailable".into());
        }
        if !self.effect_signature.read_only || self.effect_signature.symlink_following {
            return Err("Only read-only non-symlink mode supported".into());
        }
        self.check_rate_limit()?;

        // Validate file path
        let path = Path::new(file_path);
        self.validate_file_path(path)?;

        // Open each path component relative to a held directory descriptor.
        // No later path lookup is used to obtain the content or metadata.
        let file = self.open_confined(path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err("Only regular files supported".into());
        }
        #[cfg(unix)]
        if metadata.nlink() != 1 {
            return Err("Hardlinked file refused".into());
        }
        let limit = self.effect_signature.max_file_size;
        if metadata.len() > limit as u64 {
            return Err("File size exceeds limit".into());
        }
        let mut content = Vec::new();
        file.take(limit as u64 + 1).read_to_end(&mut content)?;
        if content.len() > limit {
            return Err("File size exceeds limit".into());
        }
        let checksum = self.calculate_checksum(&content);
        let file_metadata = self.extract_file_metadata(path, &metadata)?;
        let security_metadata = self.extract_security_metadata(path, &metadata)?;
        let witness_validation = WitnessValidationResult {
            valid: false, merkle_path_verified: false, field_commit_verified: false,
            timestamp_valid: false, signature_valid: false, file_hash_verified: false,
            error_message: Some("Witness verification not performed".to_string()),
        };
        let resource_access = ResourceAccessResult {
            access_granted: true, label_derivation_ok: false, declass_rule_applied: None,
            flow_violation: None, permitted_fields: vec![], content_type_verified: false,
        };

        // Update adapter state
        self.read_count += 1;
        self.last_read_time = Some(Instant::now());
        self.read_history.insert(
            file_path.to_string(),
            self.read_history.get(file_path).unwrap_or(&0) + 1,
        );

        let read_time = start_time.elapsed();

        Ok(FileReadResponse {
            file_size: content.len() as u64,
            content,
            checksum,
            file_metadata,
            read_time_ms: read_time.as_millis() as u64,
            security_metadata,
            witness_validation,
            resource_access,
        })
    }

    /// Lexical authorization; actual resolution occurs through descriptors.
    fn validate_file_path(&self, path: &Path) -> Result<(), Box<dyn Error>> {
        if !path.is_absolute() || path.components().any(|c| matches!(c, Component::ParentDir)) {
            return Err("Absolute path without parent traversal required".into());
        }
        if !self.effect_signature.allowed_paths.iter().any(|root| {
            let root = Path::new(root);
            root.is_absolute() && root != Path::new("/")
                && !root.components().any(|c| matches!(c, Component::ParentDir))
                && path != root && path.starts_with(root)
        }) {
            return Err("File path not in allowed directories".into());
        }
        if !self.effect_signature.allowed_extensions.is_empty() {
            let ext = path.extension().and_then(|x| x.to_str()).ok_or("File extension required")?;
            if !self.effect_signature.allowed_extensions.iter().any(|x| x == ext) {
                return Err("File extension not allowed".into());
            }
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    fn open_confined(&self, path: &Path) -> Result<File, Box<dyn Error>> {
        use std::ffi::CString;
        use std::os::fd::{AsRawFd, FromRawFd};
        use std::os::unix::ffi::OsStrExt;
        // Every component must be non-symlink. O_NONBLOCK prevents FIFO
        // blocking; provisioning must restrict roots to trusted regular-file
        // directories (not writable by an adversarial principal).
        let parts: Vec<_> = path.components().filter_map(|c| match c {
            Component::Normal(p) => Some(p),
            _ => None,
        }).collect();
        if parts.is_empty() { return Err("Missing file name".into()); }
        let mut parent = File::open("/")?;
        for (index, part) in parts.iter().enumerate() {
            let name = CString::new(part.as_bytes())?;
            let last = index + 1 == parts.len();
            let flags = libc::O_RDONLY | libc::O_CLOEXEC | libc::O_NOFOLLOW | libc::O_NONBLOCK
                | if last { 0 } else { libc::O_DIRECTORY };
            // SAFETY: name is NUL-terminated, parent descriptor remains owned
            // for the duration of openat, and successful fd ownership transfers once.
            let fd = unsafe { libc::openat(parent.as_raw_fd(), name.as_ptr(), flags) };
            if fd < 0 { return Err(std::io::Error::last_os_error().into()); }
            parent = unsafe { File::from_raw_fd(fd) };
        }
        Ok(parent)
    }

    #[cfg(not(target_os = "linux"))]
    fn open_confined(&self, _path: &Path) -> Result<File, Box<dyn Error>> {
        Err("Descriptor-confined file reads require Linux".into())
    }

    fn extract_file_metadata(
        &self,
        path: &Path,
        metadata: &Metadata,
    ) -> Result<FileMetadata, Box<dyn Error>> {
        let (inode, device, permissions, owner, group) = {
            #[cfg(unix)]
            {
                (
                    metadata.ino(),
                    metadata.dev(),
                    metadata.mode(),
                    metadata.uid(),
                    metadata.gid(),
                )
            }
            #[cfg(not(unix))]
            {
                (0u64, 0u64, 0u32, 0u32, 0u32)
            }
        };
        Ok(FileMetadata {
            path: path.to_string_lossy().to_string(),
            inode,
            device,
            permissions,
            owner,
            group,
            created: metadata
                .created()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok().map(|d| d.as_secs())),
            modified: metadata
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok().map(|d| d.as_secs())),
            accessed: metadata
                .accessed()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok().map(|d| d.as_secs())),
        })
    }

    /// Security metadata from the same opened descriptor.
    fn extract_security_metadata(&self, path: &Path, metadata: &Metadata) -> Result<SecurityMetadata, Box<dyn Error>> {
        #[cfg(unix)]
        let hardlink_count = metadata.nlink() as u32;
        #[cfg(not(unix))]
        let hardlink_count = 0;
        Ok(SecurityMetadata {
            path_resolved: path.to_string_lossy().to_string(),
            symlink_count: 0,
            hardlink_count,
            mount_point: None,
            filesystem_type: None,
            read_timestamp: std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs(),
            access_pattern: "descriptor_relative".to_string(),
        })
    }

    /// Calculate SHA-256 checksum of file content
    fn calculate_checksum(&self, content: &[u8]) -> String {
        let mut hasher = Sha256::new();
        hasher.update(content);
        format!("{:x}", hasher.finalize())
    }

    /// Check rate limiting constraints
    fn check_rate_limit(&self) -> Result<(), Box<dyn Error>> {
        // Check total read operations
        if self.read_count >= self.effect_signature.max_read_operations {
            return Err("Maximum read operations exceeded".into());
        }

        // Check time-based rate limiting
        if let Some(last_time) = self.last_read_time {
            let elapsed = last_time.elapsed();
            if elapsed < Duration::from_millis(100) {
                // Max 10 reads per second
                return Err("Rate limit exceeded".into());
            }
        }

        Ok(())
    }

    /// Get adapter statistics
    pub fn get_stats(&self) -> HashMap<String, String> {
        let mut stats = HashMap::new();
        stats.insert("read_count".to_string(), self.read_count.to_string());
        stats.insert(
            "last_read_time".to_string(),
            self.last_read_time
                .map(|t| t.elapsed().as_secs().to_string())
                .unwrap_or_else(|| "never".to_string()),
        );
        stats.insert(
            "effect_signature".to_string(),
            format!("{:?}", self.effect_signature),
        );
        stats.insert(
            "read_history".to_string(),
            format!("{:?}", self.read_history),
        );
        stats.insert(
            "witness_required".to_string(),
            self.effect_signature.witness_required.to_string(),
        );
        stats.insert(
            "high_assurance_mode".to_string(),
            self.effect_signature.high_assurance_mode.to_string(),
        );
        stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(target_os = "linux")]
    use std::fs::write;
    #[cfg(target_os = "linux")]
    use tempfile::tempdir;

    #[test]
    fn test_effect_signature_validation() {
        let valid_effect = FileReadEffect {
            allowed_paths: vec!["/tmp".to_string()],
            max_file_size: 1024 * 1024,
            allowed_extensions: vec!["txt".to_string()],
            read_only: true,
            max_read_operations: 100,
            timeout_ms: 30000,
            checksum_verification: true,
            symlink_following: false,
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        };

        assert!(FileReadAdapter::validate_effect_signature(&valid_effect).is_ok());
    }

    #[test]
    fn test_invalid_path_rejected() {
        let effect = FileReadEffect {
            allowed_paths: vec!["/tmp".to_string()],
            max_file_size: 1024 * 1024,
            allowed_extensions: vec![],
            read_only: true,
            max_read_operations: 100,
            timeout_ms: 30000,
            checksum_verification: true,
            symlink_following: false,
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        };

        let adapter = FileReadAdapter::new(effect).unwrap();
        let result = adapter.validate_file_path(Path::new("/etc/passwd"));
        assert!(result.is_err());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn test_file_read_with_metadata() {
        let temp_dir = tempdir().unwrap();
        let test_file = temp_dir.path().join("test.txt");
        write(&test_file, "Hello, World!").unwrap();

        let effect = FileReadEffect {
            allowed_paths: vec![temp_dir.path().to_string_lossy().to_string()],
            max_file_size: 1024 * 1024,
            allowed_extensions: vec!["txt".to_string()],
            read_only: true,
            max_read_operations: 100,
            timeout_ms: 30000,
            checksum_verification: true,
            symlink_following: false,
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        };

        let mut adapter = FileReadAdapter::new(effect).unwrap();
        let result = adapter.execute(test_file.to_str().unwrap(), None);

        assert!(result.is_ok());
        let response = result.unwrap();
        assert_eq!(response.content, b"Hello, World!");
        assert_eq!(response.file_size, 13);
        assert!(!response.checksum.is_empty());
        assert!(!response.witness_validation.valid);
        assert!(!response.resource_access.label_derivation_ok);
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn unsupported_platform_refuses_descriptor_confined_open() {
        // Test the platform boundary directly; lexical Windows path parsing
        // must not accidentally obscure the unsupported implementation.
        let adapter = FileReadAdapter::new(FileReadEffect::default()).unwrap();
        let error = adapter.open_confined(Path::new("unused.txt")).unwrap_err();
        assert_eq!(error.to_string(), "Descriptor-confined file reads require Linux");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn actual_read_rejects_traversal_symlinks_hardlinks_and_unverified_modes() {
        use std::os::unix::fs::symlink;
        let dir = tempdir().unwrap();
        let root = dir.path().join("allowed");
        std::fs::create_dir(&root).unwrap();
        let outside = dir.path().join("outside.txt");
        write(&outside, "outside").unwrap();
        let file = root.join("good.txt");
        write(&file, "inside").unwrap();
        symlink(&outside, root.join("leaf.txt")).unwrap();
        symlink(dir.path(), root.join("parent")).unwrap();
        std::fs::hard_link(&outside, root.join("hard.txt")).unwrap();
        let effect = FileReadEffect { allowed_paths: vec![root.to_string_lossy().into_owned()],
            max_file_size: 6, ..FileReadEffect::default() };
        for path in [root.join("../outside.txt"),root.join("leaf.txt"),root.join("parent/outside.txt"),
                     root.join("hard.txt"),root.join("absent.txt")] {
            let mut adapter = FileReadAdapter::new(effect.clone()).unwrap();
            assert!(adapter.execute(path.to_str().unwrap(),None).is_err(),"{path:?}");
        }
        let mut adapter = FileReadAdapter::new(effect.clone()).unwrap();
        assert_eq!(adapter.execute(file.to_str().unwrap(),None).unwrap().content,b"inside");
        write(&file, "oversized").unwrap();
        assert!(FileReadAdapter::new(effect.clone()).unwrap().execute(file.to_str().unwrap(),None).is_err());
        let mut adapter=FileReadAdapter::new(FileReadEffect{witness_required:true,..effect}).unwrap();
        assert_eq!(adapter.execute(file.to_str().unwrap(),None).unwrap_err().to_string(),
            "Verified witness and IFC adapter unavailable");
    }

    #[test]
    fn test_resource_mapping_validation() {
        let valid_resource = FileReadResource {
            doc_id: "/tmp/data.json".to_string(),
            field_path: vec!["users".to_string()],
            merkle_root: "abc123".to_string(),
            field_commit: "def456".to_string(),
            label: "internal".to_string(),
            content_type: "json".to_string(),
        };

        let effect_with_resource = FileReadEffect {
            allowed_paths: vec!["/tmp".to_string()],
            max_file_size: 1024 * 1024,
            allowed_extensions: vec!["json".to_string()],
            read_only: true,
            max_read_operations: 100,
            timeout_ms: 30000,
            checksum_verification: true,
            symlink_following: false,
            resource_mapping: Some(valid_resource),
            witness_required: true,
            high_assurance_mode: true,
        };

        assert!(FileReadAdapter::validate_effect_signature(&effect_with_resource).is_ok());
    }

    #[test]
    fn test_invalid_resource_mapping_rejected() {
        let invalid_resource = FileReadResource {
            doc_id: "".to_string(), // Empty doc_id
            field_path: vec!["users".to_string()],
            merkle_root: "".to_string(), // Empty merkle_root
            field_commit: "def456".to_string(),
            label: "internal".to_string(),
            content_type: "json".to_string(),
        };

        let effect_with_invalid_resource = FileReadEffect {
            allowed_paths: vec!["/tmp".to_string()],
            max_file_size: 1024 * 1024,
            allowed_extensions: vec!["json".to_string()],
            read_only: true,
            max_read_operations: 100,
            timeout_ms: 30000,
            checksum_verification: true,
            symlink_following: false,
            resource_mapping: Some(invalid_resource),
            witness_required: true,
            high_assurance_mode: true,
        };

        assert!(FileReadAdapter::validate_effect_signature(&effect_with_invalid_resource).is_err());
    }
}
