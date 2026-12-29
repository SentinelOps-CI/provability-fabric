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
