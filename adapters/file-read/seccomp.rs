// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

#[path = "../common/seccomp.rs"]
mod profiles;

/// Load the file-read CLI profile before performing any adapter work.
pub fn configure_seccomp() -> Result<(), Box<dyn std::error::Error>> {
    profiles::configure(profiles::Profile::FileRead)
}
