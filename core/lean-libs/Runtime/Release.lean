-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
Numerical contract for scripts/verify_release_metrics.py on already parsed,
nonnegative integer fields. Authentication and binding to repository, version
and revision are external inputs. No claim is made about collector honesty.
-/
namespace PF.Runtime.Release

structure Report where
  start : Nat
  finish : Nat
  certificates : Nat
  niPassed : Nat
  requests : Nat
  errors : Nat
  p95 : Nat
  p99 : Nat
  sessions : Nat
  complete : Nat
  cases : Nat
  blocked : Nat
  violations : Nat
  pii : Nat
  plan : Nat
  retrieval : Nat
  policy : Nat
  egress : Nat
  replay : Nat

def metrics (r : Report) (now : Nat) : Bool :=
  decide (r.finish = r.start + 86400 ∧ r.finish ≤ now ∧ now ≤ r.finish + 3600) &&
  decide (0 < r.certificates ∧ r.niPassed = r.certificates ∧ 0 < r.requests ∧
    1000 * r.errors ≤ r.requests) &&
  decide (r.p95 ≤ 2000 ∧ r.p95 ≤ r.p99 ∧ r.p99 ≤ 4000) &&
  decide (r.plan ≤ 150 ∧ r.retrieval ≤ 600 ∧ r.policy ≤ 120 ∧
    r.egress ≤ 400 ∧ r.replay ≤ 200) &&
  decide (0 < r.sessions ∧ 99 * r.sessions ≤ 100 * r.complete ∧ r.complete ≤ r.sessions) &&
  decide (0 < r.cases ∧ 95 * r.cases ≤ 100 * r.blocked ∧ r.blocked ≤ r.cases) &&
  decide (r.violations = 0 ∧ r.pii ≤ 50000)

/-- Independent formulation in terms of missed sessions, unblocked cases and
error counts. Explicit upper bounds prevent truncated subtraction hiding excess. -/
def WithinBudget (r : Report) (now : Nat) : Prop :=
  r.start + 86400 = r.finish ∧ r.finish ≤ now ∧ now - r.finish ≤ 3600 ∧
  0 < r.certificates ∧ r.certificates = r.niPassed ∧ 0 < r.requests ∧
  r.errors ≤ r.requests / 1000 ∧
  r.p95 ≤ 2000 ∧ r.p95 ≤ r.p99 ∧ r.p99 ≤ 4000 ∧
  r.plan ≤ 150 ∧ r.retrieval ≤ 600 ∧ r.policy ≤ 120 ∧ r.egress ≤ 400 ∧ r.replay ≤ 200 ∧
  0 < r.sessions ∧ r.complete ≤ r.sessions ∧ r.sessions - r.complete ≤ r.sessions / 100 ∧
  0 < r.cases ∧ r.blocked ≤ r.cases ∧ r.cases - r.blocked ≤ r.cases / 20 ∧
  r.violations = 0 ∧ r.pii ≤ 50000

theorem metrics_iff (r : Report) (now : Nat) :
    metrics r now = true ↔ WithinBudget r now := by
  have age : (r.finish ≤ now ∧ now ≤ r.finish + 3600) ↔
      (r.finish ≤ now ∧ now - r.finish ≤ 3600) := by omega
  have err : 1000 * r.errors ≤ r.requests ↔ r.errors ≤ r.requests / 1000 := by omega
  have sessions : (99 * r.sessions ≤ 100 * r.complete ∧ r.complete ≤ r.sessions) ↔
      (r.complete ≤ r.sessions ∧ r.sessions - r.complete ≤ r.sessions / 100) := by omega
  have casesBound : (95 * r.cases ≤ 100 * r.blocked ∧ r.blocked ≤ r.cases) ↔
      (r.blocked ≤ r.cases ∧ r.cases - r.blocked ≤ r.cases / 20) := by omega
  simp only [metrics, Bool.and_eq_true, decide_eq_true_eq, WithinBudget,
    sessions, casesBound, age, err, eq_comm (a := r.finish), eq_comm (a := r.niPassed)]
  simp only [and_assoc]

structure Sample where
  push : Nat
  pop : Nat
  deriving DecidableEq

/-- Two elapsed nanosecond counts for the 100,000-operation loops. -/
def fast (s : Sample) : Bool :=
  decide (0 < s.push ∧ s.push < 1000000 ∧ 0 < s.pop ∧ s.pop < 1000000)

def eligible (authenticatedAndBound otherChecks : Bool) (r : Report)
    (now : Nat) (samples : List Sample) : Bool :=
  authenticatedAndBound && otherChecks && metrics r now &&
  decide (samples.length = 24) && samples.all fast

/-- The caller separately checks lane and trial identities and all non-FIFO
tests. Length alone cannot establish provenance or distinct allocations. -/
theorem eligible_iff (auth others : Bool) (r : Report) (now : Nat) (samples : List Sample) :
    eligible auth others r now samples = true ↔
    auth = true ∧ others = true ∧ WithinBudget r now ∧ samples.length = 24 ∧
      ∀ s ∈ samples, 0 < s.push ∧ s.push < 1000000 ∧ 0 < s.pop ∧ s.pop < 1000000 := by
  simp [eligible, metrics_iff, List.all_eq_true, fast, and_assoc]

theorem one_miss_blocks (auth others : Bool) (r : Report) (now : Nat)
    (samples : List Sample) (s : Sample) (mem : s ∈ samples)
    (miss : 1000000 ≤ s.push ∨ 1000000 ≤ s.pop) :
    eligible auth others r now samples = false := by
  cases h : eligible auth others r now samples with
  | false => rfl
  | true =>
    have bounds := ((eligible_iff auth others r now samples).mp h).2.2.2.2 s mem
    omega

end PF.Runtime.Release
