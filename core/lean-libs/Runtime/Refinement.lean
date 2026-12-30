/-
SPDX-License-Identifier: Apache-2.0
Copyright 2025 Provability-Fabric Contributors
-/
import Runtime.MicroInterp

/-!
Refinement for the executable interpreter. A run records every event,
including rejected events. Acceptance must be checked on the final state.
The statements below concern the Lean machine and its string-keyed clauses.
-/

namespace PF.Runtime

/-- Running the interpreter and replaying its trace give the same verdict,
including when execution resumes from a state other than the start state. -/
theorem interp_run_verdict {σ : Type} (M : DFAM σ) (init : IState σ)
    (es : List (Event × State)) :
    M.acc (interp_run M init es).1.σ =
      acceptsFrom M init.σ (interp_run M init es).2 := by
  induction es generalizing init with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | mk evt st => exact ih (interp_step M init evt st).1

/-- For a freshly started compiled policy, the final bit is true precisely
when each recorded step has a witness in the generated semantics. -/
theorem micro_refine_complete (clauses : List ActionClause) (st : State)
    (es : List (Event × State)) :
    let run := interp_run (compileClauses clauses) ⟨true, st⟩ es
    run.1.σ = true ↔ Mediated (semanticsFromClauses clauses) run.2 := by
  let M := compileClauses clauses
  let init : IState Bool := ⟨true, st⟩
  change M.acc (interp_run M init es).1.σ = true ↔ _
  rw [interp_run_verdict]
  exact dfa_semantics_match clauses _

/-- A rejection persists across every continuation, including an empty one. -/
theorem rejected_continuation (clauses : List ActionClause) (st : State)
    (es : List (Event × State)) :
    (interp_run (compileClauses clauses) ⟨false, st⟩ es).1.σ = false := by
  let M := compileClauses clauses
  change M.acc (interp_run M ⟨false, st⟩ es).1.σ = false
  rw [interp_run_verdict]
  exact acceptsFrom_false clauses _

/-- Two monitors consume the same trace in lockstep. -/
def productDFA {σ ρ : Type} (A : DFAM σ) (B : DFAM ρ) : DFAM (σ × ρ) where
  start := (A.start, B.start)
  acc := fun s => A.acc s.1 && B.acc s.2
  δ := fun s e => (A.δ s.1 e, B.δ s.2 e)

theorem product_verdict {σ ρ : Type} (A : DFAM σ) (B : DFAM ρ)
    (a : σ) (b : ρ) (τ : Trace) :
    acceptsFrom (productDFA A B) (a, b) τ =
      (acceptsFrom A a τ && acceptsFrom B b τ) := by
  induction τ generalizing a b with
  | nil => rfl
  | cons step _ ih => exact ih (A.δ a step.evt) (B.δ b step.evt)

/-- Both directions hold without any assumption about the input trace. -/
theorem compositional_refinement {σ ρ : Type} (A : DFAM σ) (B : DFAM ρ) (τ : Trace) :
    accepts (productDFA A B) τ ↔ accepts A τ ∧ accepts B τ := by
  change acceptsFrom (productDFA A B) (A.start, B.start) τ = true ↔ _
  rw [product_verdict, Bool.and_eq_true]
  rfl

theorem refinement_transitive {σ ρ : Type} (A : DFAM σ) (B : DFAM ρ) (sem : Semantics)
    (hab : ∀ τ, accepts A τ → accepts B τ)
    (hmed : ∀ τ, accepts B τ → Mediated sem τ) :
    ∀ τ, accepts A τ → Mediated sem τ :=
  fun τ h => hmed τ (hab τ h)

/-- Safety requires a separate invariant proof for the supplied semantics. -/
theorem refinement_preserves_safety {σ : Type} (M : DFAM σ) (sem : Semantics)
    (href : ∀ τ, accepts M τ → Mediated sem τ) (hsafe : BundleSafeType sem)
    (τ : Trace) (h : accepts M τ) : Conj sem.Invariants τ ∧ sem.NonInterf τ :=
  hsafe τ (href τ h)

end PF.Runtime
