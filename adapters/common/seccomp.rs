// SPDX-License-Identifier: Apache-2.0
//! Restricted Linux x86_64 syscall profiles for the adapter CLIs.
//!
//! The deployment must separately constrain mounts, destinations,
//! credentials, inherited descriptors and network access.

use libseccomp::{ScmpAction, ScmpArgCompare, ScmpCompareOp, ScmpFilterContext, ScmpSyscall};
use std::error::Error;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    FileRead,
    HttpGet,
}

const COMMON: &[&str] = &[
    "read",
    "readv",
    "pread64",
    "close",
    "fstat",
    "newfstatat",
    "stat",
    "lstat",
    "statx",
    "lseek",
    "readlink",
    "readlinkat",
    "access",
    "faccessat",
    "faccessat2",
    "getcwd",
    "getdents64",
    "mmap",
    "mprotect",
    "munmap",
    "mremap",
    "madvise",
    "brk",
    "exit",
    "exit_group",
    "rt_sigreturn",
    "rt_sigaction",
    "rt_sigprocmask",
    "sigaltstack",
    "clock_gettime",
    "gettimeofday",
    "clock_nanosleep",
    "nanosleep",
    "getrandom",
    "futex",
    "getpid",
    "gettid",
    "getuid",
    "geteuid",
    "getgid",
    "getegid",
    "sched_yield",
    "sched_getaffinity",
    "prlimit64",
    "fcntl",
    "set_tid_address",
    "set_robust_list",
    "rseq",
    "restart_syscall",
];

const HTTP: &[&str] = &[
    "socket",
    "connect",
    "sendto",
    "recvfrom",
    "sendmsg",
    "recvmsg",
    "getsockname",
    "getpeername",
    "getsockopt",
    "setsockopt",
    "shutdown",
    "epoll_create1",
    "epoll_ctl",
    "epoll_wait",
    "epoll_pwait",
    "eventfd2",
    "poll",
    "ppoll",
    "select",
    "pselect6",
    "ioctl",
];

/// Install the selected profile before the adapter starts handling requests.
pub fn configure(profile: Profile) -> Result<(), Box<dyn Error>> {
    build_filter(profile)?.load()?;
    Ok(())
}

fn build_filter(profile: Profile) -> Result<ScmpFilterContext, Box<dyn Error>> {
    // Name resolution relies on recoverable errors for unavailable OS
    // facilities. Keep those calls denied without expanding the HTTP list.
    let default_action = match profile {
        Profile::FileRead => ScmpAction::KillProcess,
        Profile::HttpGet => ScmpAction::Errno(libc::EPERM),
    };
    let mut filter = ScmpFilterContext::new(default_action)?;
    filter.set_ctl_nnp(true)?;
    filter.set_ctl_tsync(true)?;

    // libc, Rust allocator, file metadata, clocks and process termination.
    for &name in COMMON {
        filter.add_rule(ScmpAction::Allow, ScmpSyscall::from_name(name)?)?;
    }

    // Permit read-only opens, including TLS trust roots and NSS configuration.
    // openat2 is deliberately excluded because its flags are behind a pointer.
    let prohibited = (libc::O_ACCMODE
        | libc::O_CREAT
        | libc::O_TRUNC
        | libc::O_APPEND
        | (libc::O_TMPFILE & !libc::O_DIRECTORY)) as u64;
    for (name, arg) in [("open", 1), ("openat", 2)] {
        filter.add_rule_conditional(
            ScmpAction::Allow,
            ScmpSyscall::from_name(name)?,
            &[ScmpArgCompare::new(
                arg,
                ScmpCompareOp::MaskedEqual(prohibited),
                0,
            )],
        )?;
    }

    // Only allow the file adapter to write its normal CLI output descriptors.
    for name in ["write", "writev"] {
        let syscall = ScmpSyscall::from_name(name)?;
        if profile == Profile::FileRead {
            for fd in [1, 2] {
                filter.add_rule_conditional(
                    ScmpAction::Allow,
                    syscall,
                    &[ScmpArgCompare::new(0, ScmpCompareOp::Equal, fd)],
                )?;
            }
        } else {
            // The HTTP client also needs to write to connected sockets.
            filter.add_rule(ScmpAction::Allow, syscall)?;
        }
    }

    if profile == Profile::HttpGet {
        for &name in HTTP {
            filter.add_rule(ScmpAction::Allow, ScmpSyscall::from_name(name)?)?;
        }
        // Tokio's signal driver uses an unnamed AF_UNIX socket pair.
        // Keep this additional capability scoped to the HTTP profile.
        filter.add_rule_conditional(
            ScmpAction::Allow,
            ScmpSyscall::from_name("socketpair")?,
            &[ScmpArgCompare::new(
                0,
                ScmpCompareOp::Equal,
                libc::AF_UNIX as u64,
            )],
        )?;
        // DNS resolution uses blocking worker threads. Do not permit
        // ordinary process creation or namespace creation through clone.
        let required = libc::CLONE_THREAD as u64;
        let forbidden = (libc::CLONE_NEWNS
            | libc::CLONE_NEWCGROUP
            | libc::CLONE_NEWUTS
            | libc::CLONE_NEWIPC
            | libc::CLONE_NEWUSER
            | libc::CLONE_NEWPID
            | libc::CLONE_NEWNET
            | libc::CLONE_VFORK
            | libc::CLONE_PTRACE
            | libc::CLONE_UNTRACED) as u64;
        filter.add_rule_conditional(
            ScmpAction::Allow,
            ScmpSyscall::from_name("clone")?,
            &[ScmpArgCompare::new(
                0,
                ScmpCompareOp::MaskedEqual(required | forbidden),
                required,
            )],
        )?;
        // glibc falls back to clone when clone3 is unavailable. Its pointer
        // argument cannot be inspected by classic seccomp.
        filter.add_rule(
            ScmpAction::Errno(libc::ENOSYS),
            ScmpSyscall::from_name("clone3")?,
        )?;
    }

    Ok(filter)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_filters_default_to_denial() -> Result<(), Box<dyn Error>> {
        for (profile, expected) in [
            (Profile::FileRead, ScmpAction::KillProcess),
            (Profile::HttpGet, ScmpAction::Errno(libc::EPERM)),
        ] {
            let filter = build_filter(profile)?;
            assert_eq!(filter.get_act_default()?, expected);
            assert!(filter.get_ctl_nnp()?);
            assert!(filter.get_ctl_tsync()?);
        }
        Ok(())
    }

    #[test]
    fn unconditional_groups_match_lean() {
        let expected: serde_json::Value =
            serde_json::from_str(include_str!("syscall-names.json")).unwrap();
        assert_eq!(expected["common"], serde_json::json!(COMMON));
        assert_eq!(expected["http"], serde_json::json!(HTTP));
    }
}
