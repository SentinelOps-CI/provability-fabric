# Legacy runtime red-team disposition

The former redteam_runner.py was not an execution adapter. It emitted the
prompt using shell echo in BusyBox, treated pod failure as a possible success,
used a non-run-specific ledger key and inserted the expected score when no
observed result was present. The legacy chart invocation also installed a
standalone controller without a registered webhook or a functioning verifier.

The replacement retains the corpus and reports every planned case as
NOT_EXECUTED. It exits nonzero and has no Kubernetes or ledger client. The
existing PR runtime-redteam job remains a blocker, with explicit disposition
artifact; it is not replaced by a green offline check or an admission-only
test. Actual Kubernetes admission qualification is separate.

Reopening runtime qualification requires an actual workload execution
adapter, independently specified positive and negative controls, authentic
event ingress, a mediation point before irreversible effects, unique
run/case identities, and an independently read committed ledger event
correlated to the observed decision and effect. Missing execution, transport
error, stale records, workload crash, or unmatched outcomes cannot pass.

Additional source findings: the watcher reads LOG_FILE in repeated whole-file
polls, silently ignores malformed lines, does not act on the false verdict
returned by process_action/process_assumption, and records guard trips in a
local file rather than committing the expected capsule risk record. The
admission watcher mounts private log storage and does not establish workload
event ingress. These are not evidence of a deployed exploit. Do not treat
a log monitor as pre-effect enforcement absent an actual mediation contract.
