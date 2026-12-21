# Effect registry semantics

The previous fallback allowed unregistered HTTP resources by substring
matching and almost every file read by negative string tests. The new
registry denies unregistered resources, expired entries, wildcards and
entries with any unevaluated constraint. Exact resource/type membership is
necessary but not sufficient for effect execution. This API does not
authenticate a principal or prove a resource constraint, mediate a syscall,
enforce a namespace, or establish an external effect. Tests are named for
actual registry semantics; native Rust adapter/seccomp and signed effect
experiments remain independent. The API is not a production authorization
authority. No new production caller has been wired.
