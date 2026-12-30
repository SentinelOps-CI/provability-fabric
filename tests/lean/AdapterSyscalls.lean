/-
SPDX-License-Identifier: Apache-2.0
The two name tables used by the Linux x86_64 adapter profiles. Rules
installed separately, including writes, are outside this model.
-/
import Lean.Data.Json

namespace AdapterSyscalls

/-- Names shared by the file and HTTP profiles. -/
def common : List String :=
  ["read", "readv", "pread64", "close", "fstat", "newfstatat", "stat", "lstat",
   "statx", "lseek", "readlink", "readlinkat", "access", "faccessat", "faccessat2",
   "getcwd", "getdents64", "mmap", "mprotect", "munmap", "mremap", "madvise",
   "brk", "exit", "exit_group", "rt_sigreturn", "rt_sigaction", "rt_sigprocmask",
   "sigaltstack", "clock_gettime", "gettimeofday", "clock_nanosleep", "nanosleep",
   "getrandom", "futex", "getpid", "gettid", "getuid", "geteuid", "getgid",
   "getegid", "sched_yield", "sched_getaffinity", "prlimit64", "fcntl",
   "set_tid_address", "set_robust_list", "rseq", "restart_syscall"]

/-- Extra names installed for the HTTP profile. -/
def http : List String :=
  ["socket", "connect", "sendto", "recvfrom", "sendmsg", "recvmsg", "getsockname",
   "getpeername", "getsockopt", "setsockopt", "shutdown", "epoll_create1",
   "epoll_ctl", "epoll_wait", "epoll_pwait", "eventfd2", "poll", "ppoll",
   "select", "pselect6", "ioctl"]

private theorem disjoint_of_check {xs ys : List String}
    (h : xs.all (fun x => decide (x ∉ ys)) = true) :
    ∀ x ∈ xs, x ∉ ys := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem separated : ∀ name ∈ http, name ∉ common :=
  disjoint_of_check (by decide)

/-- These names have separate rules, including profile-specific write
handling. Neither table provides a blanket grant for them. -/
theorem separate_rules :
    ∀ name ∈ ["open", "openat", "clone", "write", "writev", "socketpair", "clone3"],
      name ∉ common ++ http :=
  disjoint_of_check (by decide)

/-- Pin these names independently of future edits to the HTTP table. -/
theorem file_excludes_network :
    ∀ name ∈ ["socket", "connect", "sendto", "recvfrom", "sendmsg", "recvmsg",
      "getsockname", "getpeername", "getsockopt", "setsockopt", "shutdown"],
      name ∉ common :=
  disjoint_of_check (by decide)

end AdapterSyscalls

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("common", Lean.toJson AdapterSyscalls.common),
    ("http", Lean.toJson AdapterSyscalls.http)]).compress
