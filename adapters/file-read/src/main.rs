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

use std::env;
use std::error::Error;
use std::process;

use fileread_adapter::{FileReadAdapter, FileReadEffect};

#[cfg(all(feature = "seccomp", not(all(target_os = "linux", target_arch = "x86_64"))))]
compile_error!("The adapter seccomp profile is supported only on Linux x86_64");

#[cfg(all(feature = "seccomp", target_os = "linux", target_arch = "x86_64"))]
#[path = "../../common/seccomp.rs"]
mod seccomp;


fn main() -> Result<(), Box<dyn Error>> {
    // Configure seccomp if enabled
    #[cfg(feature = "seccomp")]
    {
        if let Err(e) = seccomp::configure(seccomp::Profile::FileRead) {
            eprintln!("Failed to configure seccomp: {}", e);
            process::exit(1);
        }
    }

    // Parse command line arguments
    let args: Vec<String> = env::args().collect();
    let (file_path, expected_digest) = match args.as_slice() {
        [_, path] => (path.as_str(), None),
        [_, mode, path, digest] if mode == "--bound-json" => {
            if digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
                return Err("Expected lowercase SHA-256 digest".into());
            }
            (path.as_str(), Some(digest.as_str()))
        }
        _ => return Err("Usage: fileread-adapter <path> OR --bound-json <path> <sha256>".into()),
    };

    // Create effect signature
    let effect_signature = FileReadEffect {
        allowed_paths: vec![env::var("PF_FILE_READ_ROOT").map_err(|_| "Explicit PF_FILE_READ_ROOT required")?],
        max_file_size: if expected_digest.is_some() { 64 * 1024 } else { 100 * 1024 * 1024 },
        allowed_extensions: vec![],       // Allow all extensions for this example
        read_only: true,
        max_read_operations: 1000,
        timeout_ms: 30000,
        checksum_verification: true,
        symlink_following: false, // Security: don't follow symlinks
        resource_mapping: None,
        witness_required: false,
        high_assurance_mode: false,
    };

    // Create adapter
    let mut adapter = match FileReadAdapter::new(effect_signature) {
        Ok(adapter) => adapter,
        Err(e) => {
            eprintln!("Failed to create adapter: {}", e);
            process::exit(1);
        }
    };

    // Execute file read (no witness for this example)
    match adapter.execute(file_path, None) {
        Ok(response) => {
            if let Some(expected) = expected_digest {
                if response.checksum != expected {
                    return Err("Content digest mismatch".into());
                }
                // Only the verified snapshot is emitted. Do not emit partial
                // content, witness claims, path metadata or diagnostic previews.
                let result = serde_json::json!({
                    "type": "bound_file_snapshot",
                    "sha256": response.checksum,
                    "size": response.content.len(),
                    "content": response.content
                });
                println!("{}", serde_json::to_string(&result)?);
                return Ok(());
            }
            println!("File Read Response:");
            println!("File Size: {} bytes", response.file_size);
            println!("Checksum: {}", response.checksum);
            println!("Read Time: {}ms", response.read_time_ms);

            // Print file metadata
            println!("\nFile Metadata:");
            println!("Path: {}", response.file_metadata.path);
            println!("Inode: {}", response.file_metadata.inode);
            println!("Device: {}", response.file_metadata.device);
            println!("Permissions: {:o}", response.file_metadata.permissions);
            println!("Owner: {}", response.file_metadata.owner);
            println!("Group: {}", response.file_metadata.group);

            if let Some(created) = response.file_metadata.created {
                println!("Created: {}", created);
            }
            if let Some(modified) = response.file_metadata.modified {
                println!("Modified: {}", modified);
            }
            if let Some(accessed) = response.file_metadata.accessed {
                println!("Accessed: {}", accessed);
            }

            // Print security metadata
            println!("\nSecurity Metadata:");
            println!(
                "Path Resolved: {}",
                response.security_metadata.path_resolved
            );
            println!(
                "Symlink Count: {}",
                response.security_metadata.symlink_count
            );
            println!(
                "Hardlink Count: {}",
                response.security_metadata.hardlink_count
            );
            println!(
                "Read Timestamp: {}",
                response.security_metadata.read_timestamp
            );
            println!(
                "Access Pattern: {}",
                response.security_metadata.access_pattern
            );

            // Print file content (first 200 bytes)
            let content_preview = if response.content.len() > 200 {
                &response.content[..200]
            } else {
                &response.content
            };

            println!("\nContent Preview (first {} bytes):", content_preview.len());
            if let Ok(content_str) = String::from_utf8(content_preview.to_vec()) {
                println!("{}", content_str);
            } else {
                println!("[Binary content - {} bytes]", content_preview.len());
            }

            // Print adapter statistics
            let stats = adapter.get_stats();
            println!("\nAdapter Statistics:");
            for (key, value) in stats {
                println!("{}: {}", key, value);
            }
        }
        Err(e) => {
            eprintln!("File read failed: {}", e);
            process::exit(1);
        }
    }

    Ok(())
}
