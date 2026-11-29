# Replay guarantees

## Replay model

`pf evidence replay` consumes an Evidence v0.1 or v0.2 bundle, runs strict validation, and verifies execution-trace self-consistency. With `--execute`, it runs the in-tree KIT-compatible overlay (`tests/replay/overlays/replay_run.py`) using v0.2 `replay_context` or inferred fixture paths. The overlay is an event-dispatch simulation: recognized event types return status records rather than executing named functions, enforcing policies, or reproducing external effects.

## Modes

| Mode | Flags | Guarantees |
|------|-------|------------|
| Static (default) | none | Schema, digests, `trace_digest`, optional `replay_context` path checks |
| Authenticated static | `--execution-attestation-trust PATH` | Static checks plus independent Ed25519 signature and exact trace-reference verification |
| Execute | `--execute` | Static checks plus fresh KIT simulation output and certificate consistency checks |
| Low-view | `--execute --low-view` | Two KIT runs + `oracles/lowview_equal.py` determinism check |

v0.1 bundles without `replay_context` continue to work in static mode only.

Authenticated static replay uses the same independently selected trust policy as `pf evidence validate`. It is deliberately incompatible with `--execute` and `--low-view`: the execution-attestation profile signs the evidence trace reference, not the separate KIT inputs or environment. A signature over the former does not authenticate the latter. Use a fresh verifier-controlled output directory for each simulation; pre-existing certificate paths are rejected. Both bundle and output directories must be stable under verifier control.

## Replayable claims

A bundle replay **may** establish:

- Bundle manifest schema conformance (v0.1 or v0.2)
- Artifact presence and byte-level digests
- `bundle_digest` integrity
- `trace_digest` self-consistency when an `execution-trace` artifact is present
- With `--execute`: KIT runner completed with exit code 0 for resolved trace/fixtures
- With `--low-view`: low-view oracle pass between two KIT outputs

## Non-replayable claims

Replay **does not** establish:

- Execution of named functions, real-world effect reproduction or semantic policy enforcement by the KIT overlay
- Cryptographic provenance of the simulated replay certificate (its SHA-256 field is not a signature under a trusted key)
- CERT DSSE signature validity (use CERT tooling)
- PCS science-claim admission
- Policy or proof correctness
- Morph environment reproducibility
- PCS or spec-tar lane compatibility

## Determinism assumptions

- Canonical JSON digest rules in [`core/evidence/digest.go`](https://github.com/SentinelOps-CI/provability-fabric/blob/main/core/evidence/digest.go) are stable for a given input object
- Trace files on disk are unchanged between pack and replay
- KIT Python dependencies match `external/TRACE-REPLAY-KIT/runner/requirements.txt`
- Clock fields in reports (`replayed_at`) are not used for pass/fail

## External dependency assumptions

- `specs/evidence/v0.1/schemas/` (and v0.2 bundle schema when applicable) present in checkout
- `make submodules` for `--execute` / `--low-view`
- Artifact paths resolve relative to bundle base directory (`--base-dir`)

## Report structure (v0.2 fields)

| Field | Meaning |
|-------|---------|
| `status` | Overall `pass` or `fail` |
| `static_status` | Static validation + trace digest phase |
| `attestation_status` | Independent signature/reference verification result when explicitly requested; overall status also requires static replay checks |
| `replay_semantics` | `event-dispatch-simulation` for the in-tree execute profile |
| `execute_status` | KIT simulation result when `--execute` |
| `kit_exit_code` | Process exit code from KIT runner |
| `low_view_result` | Low-view oracle result when requested |
| `trace_found` | Whether an execution-trace artifact was present |
| `errors` / `warnings` | Machine-readable messages |

## Failure interpretation

| Failure | Meaning |
|---------|---------|
| Static fail | Fix bundle, artifacts, or digests before execute |
| Execute fail | KIT trace/fixtures mismatch or runner error |
| Low-view fail | Non-deterministic outputs between two runs |

## Related commands

- `pf evidence trace import` — convert KIT trace JSON to v0.1 execution-trace artifact
- `so trace run` — direct KIT invocation without Evidence bundle coupling
