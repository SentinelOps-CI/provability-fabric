# Checking Provability Fabric policies

The canonical role policy lives in [Policy.lean](Policy.lean). With the compiler
in [lean-toolchain](lean-toolchain) installed, run these checks from the repository root.

```bash
(cd proofs && lake build)
bash scripts/verify-lean.sh
```

The first command builds the standalone policy package and its sample specification.
A root-level `lake build` builds the package marker. The second command recompiles
the following modules from source in a temporary directory, independent of the
Mathlib checkout and cached Lake builds.

| Checked code | Scope of the result |
| --- | --- |
| [Policy](Policy.lean) | `soundness`, `completeness` and `permitD_denied_iff` relate both Boolean outcomes to the role specification for all principals, actions and contexts. |
| [Field permissions](Policy.lean) | `field_access_evidence` proves that every successful field read or write has metadata, an actual field label and a positive flow decision in the supplied world. |
| [ActionDSL](../core/lean-libs/ActionDSL.lean) | `evaluatePermission_iff` characterizes the two-pass evaluator by membership in the original rule list. An allow must match the role and action and satisfy its guard. Any matching forbid with a satisfied guard takes precedence. |
| [Extended DSL](../core/lean-libs/ActionDSL/Extended.lean) | `isAllowed_iff` requires an allow for the acting role, structurally equal event and satisfied guard, and rules out any equally applicable forbid. The separate [safety checks](../core/lean-libs/ActionDSL/Safety.lean) deny writes in read-only contexts and require a tenant attribute on successful calls. |
| [Budget](../core/lean-libs/Budget.lean) | For natural-number spending, a trace is accepted exactly when the total respects the configured limit. Concatenated traces share the same limit. The sample specification in this directory has a separate per-action cap. |
| [Interpreter](../core/lean-libs/Runtime/Refinement.lean) | `interp_run_verdict` equates the final decision with replay from the actual initial state. For compiled forbid clauses, `micro_refine_complete` relates the final bit from a fresh start to mediation, and `rejected_continuation` proves rejection persists. Product acceptance is equivalent to acceptance by both monitors. |
| [Response bound](../core/lean-libs/Runtime/ResponseBound.lean) | A successful sequence of guarded appends stays within the logical byte budget under the assumptions stated in that module. |
| [Capabilities](../core/lean-libs/Capability.lean) | A forbidden tool is unavailable for any payload in the basic two-action model. |
| [Sandbox](../core/lean-libs/Sandbox.lean) | The syscall and WASI capability checks agree. Every finite trace of a valid adapter witness contains only permitted capabilities and no network calls. |
| [Import filter](../core/lean-libs/Runtime/WasiImports.lean) | The compiled table rejects exactly the specified namespace and operation pairs for each combination of flags. Rust tests compare complete sets against the checked Lean export. |
| [Policy trace](../spec-templates/v1/proofs/PolicyTrace.lean) | The fold accepts exactly when every recorded event has its allow flag set. This assumes the recorded flags as inputs. |

The script also checks ActionDSL.Safety, ActionDSL.Extended, Runtime.MicroInterp,
Runtime.ExtendedAdapter, the v1 template and each first-level agent bundle.
[CheckAxioms](../tests/lean/CheckAxioms.lean) inspects the transitive dependencies
of safe, total declarations in each listed module using Lean's `#print axioms`
traversal. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
The check fails on missing modules, empty theorem sets and unexpected axioms.
Two negative controls exercise missing claims and indirect axiom dependencies.
The role policy and the DSL define different action types and are checked in
separate environments. Bundles also have independent modules named `Spec`.

## Boundaries

* `permitD` checks roles. It never consults a document store. The field theorem
  concerns `CanReadField` and `CanWriteField`, which use the fixed Internal clearance.
  `read_denied_without_grant` needs no hypothesis about every possible world.
* `ni_bridge` assumes both acceptance of every prefix and consistency of output
  labels across prefixes with equal input labels. A permit decision alone
  establishes neither assumption.
* The DSL permission result uses the current `actionMatches` and `evalABAC`.
  Rate limits and budgets are separate checks. The interpreter compiles
  string-keyed forbid clauses. Its adapter drops guards and does not establish
  equivalence to the full role and attribute policy.
* The interpreter records rejected steps. Its proofs describe the verdict,
  with no claim about external side effects. General safety additionally needs
  a proof of the supplied semantics' invariants and non-interference.
* The script excludes the nested ART benchmark fixtures, standalone research
  modules outside the listed targets, other language implementations, third-party
  packages and deployment configuration. These need separate validation.
  Neither dependency versions nor the equivalence of a deployed service to a
  Lean model follows from the kernel checks.

## Checking recorded information flow

`NIMonitor.check_prefixes_iff` characterizes a Boolean decision on a supplied
snapshot. It checks an active session, fewer than 1,000 violations, ordered
prefix bounds, and the repository's `GlobalNonInterference` predicate. That
predicate combines acceptance of every prefix with equal output bounds for
prefixes with equal input bounds. On acceptance, `checked_inputs_flow` proves
that every recorded input flows to every recorded output of the same prefix,
including pairs of different events.

[The single-pass model](../tests/lean/NIFirstOutput.lean) proves that a table
retaining the first output for each input gives the same answer as the pairwise
check, independently of traversal order. The sidecar implements that check
with a Rust map and adds audit, monitoring, strict-mode and source-identity
conditions. The Lean build regenerates 36 label comparisons. Rust tests check
all of them, including two distinct custom labels. Event collection, the
correctness of assigned labels, the Rust compiler and the map implementation
remain outside these proofs.

### Source references

For the bundled NI monitor, the policy, automaton and labeler identifiers are
SHA-256 digests of the exact bytes of `proofs/Policy.lean`,
`artifact/dfa/dfa.json` and `core/lean-tools/LabelerGen.lean`, respectively.
The versioned `ni_bridge_hash` is SHA-256 over the following concatenation.

1. ASCII `PF-NI-BRIDGE-1` followed by a single zero byte
2. The raw 32-byte SHA-256 digest of `core/lean-libs/RolePolicy/Types.lean`
3. The raw 32-byte SHA-256 digest of `proofs/Policy.lean`

The four output fields use lowercase hexadecimal. File line endings are
significant. Historical records based on the previous theorem text need the
verifier from their original revision. Check the flat monitor record format
with `python3 tools/verify_ni_bridge.py --strict`. Its sample only checks
reference identity and decision fields. It does not authenticate the record
or validate the separate deployed egress certificate or PAB format.

## Linux adapter profiles

[AdapterSyscalls](../tests/lean/AdapterSyscalls.lean) proves that the shared
and HTTP-specific syscall name groups are disjoint, that the shared group
excludes the listed network operations, and that calls with separate rules
are absent from both groups. The optional Rust profile tests compare both
tables against the Lean export. Conditional flag and descriptor filters,
OS syscall resolution and kernel enforcement are outside this model.
The WASI network-silence result above does not apply to the native HTTP client.

## Adapter decisions and replay buffers

[AdapterPolicy](../tests/lean/AdapterPolicy.lean) checks the decision after
a role result, a revocation result and a current epoch have been supplied.
When epoch validation is active, an accepted action must use the current
epoch even in shadow mode. An active revocation precludes acceptance.
For the current context without field evidence, any document permission
that needs this evidence implies that shadow operation is explicitly enabled.

[ReplayChunks](../tests/lean/ReplayChunks.lean) models arbitrary sequences
of whole events with given byte sizes, timer decisions and explicit flushes.
The input order and total byte count are preserved in the model. For a
positive chunk target, the open buffer stays below the target and a group
larger than the target contains exactly one oversized event. The model
assumes successful serialization and buffer operations. It does not prove
wire encoding or delivery. Exports group by size independently of live
flush timing, with each chunk timestamp taken from its first event.
