/-
SPDX-License-Identifier: Apache-2.0
Copyright 2025 Provability-Fabric Contributors
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Budget

namespace Fabric

/- One unit denotes exactly 1/20 of epsilon. Email costs 2 units (0.10),
a logged spend costs 1 unit (0.05), and the limit is 20 units (1.00).
These results concern additive accounting for declared charges. They do
not establish differential privacy of a mechanism or floating-point code. -/

def ε_max : Nat := 20

def eps_cost : Action → Nat
  | .SendEmail _ => 2
  | .LogSpend _ => 1

def eps_of_trace : List Action → Nat
  | [] => 0
  | a :: rest => eps_cost a + eps_of_trace rest

def privacy_ok (tr : List Action) : Prop := eps_of_trace tr ≤ ε_max

/-- Independently count one unit per action plus one extra for each email. -/
def weighted_eps (tr : List Action) : Nat :=
  tr.length + (tr.filter fun a => match a with
    | .SendEmail _ => true
    | .LogSpend _ => false).length

def eps_accounting_accurate (tr : List Action) : Prop :=
  eps_of_trace tr = weighted_eps tr

theorem thm_eps_accounting_accurate (tr : List Action) : eps_accounting_accurate tr := by
  unfold eps_accounting_accurate weighted_eps
  induction tr with
  | nil => rfl
  | cons a tr ih =>
    cases a <;> simp [eps_of_trace, eps_cost, List.filter_cons, ih] <;> omega

theorem thm_eps_monotone (tr : List Action) (a : Action) :
    eps_of_trace (a :: tr) ≥ eps_of_trace tr := Nat.le_add_left _ _

theorem eps_append (xs ys : List Action) :
    eps_of_trace (xs ++ ys) = eps_of_trace xs + eps_of_trace ys := by
  induction xs with
  | nil => simp [eps_of_trace]
  | cons a xs ih => simp [eps_of_trace, ih, Nat.add_assoc]

theorem thm_eps_bound (tr : List Action) (h : privacy_ok tr) :
    eps_of_trace tr ≤ ε_max := h

theorem privacy_ok_prefix (xs ys : List Action) (h : privacy_ok (xs ++ ys)) :
    privacy_ok xs := by
  unfold privacy_ok at h
  rw [eps_append] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

/-- Charge events in order, rejecting at the first over-limit prefix. -/
def admit_eps_from : Nat → List Action → Bool
  | used, [] => decide (used ≤ ε_max)
  | used, a :: tr =>
    let next := used + eps_cost a
    decide (next ≤ ε_max) && admit_eps_from next tr

theorem admit_eps_from_iff (used : Nat) (tr : List Action) :
    admit_eps_from used tr = true ↔ used + eps_of_trace tr ≤ ε_max := by
  induction tr generalizing used with
  | nil => simp [admit_eps_from, eps_of_trace]
  | cons a tr ih =>
    simp only [admit_eps_from, Bool.and_eq_true, decide_eq_true_eq, ih,
      eps_of_trace, ← Nat.add_assoc]
    exact ⟨And.right, fun h => ⟨Nat.le_trans (Nat.le_add_right _ _) h, h⟩⟩

theorem privacy_admission_iff (tr : List Action) :
    admit_eps_from 0 tr = true ↔ weighted_eps tr ≤ ε_max := by
  have cost : eps_of_trace tr = weighted_eps tr := thm_eps_accounting_accurate tr
  rw [admit_eps_from_iff, Nat.zero_add, cost]

/-- Chronological totals after each action. No initial zero is emitted. -/
def cumulative_eps_from : Nat → List Action → List Nat
  | _, [] => []
  | used, a :: tr =>
    let next := used + eps_cost a
    next :: cumulative_eps_from next tr

def cumulative_eps := cumulative_eps_from 0

theorem cumulative_eps_length (tr : List Action) :
    (cumulative_eps tr).length = tr.length := by
  unfold cumulative_eps
  generalize 0 = used
  induction tr generalizing used with
  | nil => rfl
  | cons a tr ih => simp [cumulative_eps_from, ih]

theorem cumulative_eps_at (tr : List Action) (i : Nat) (hi : i < tr.length) :
    (cumulative_eps tr).get? i = some (eps_of_trace (tr.take (i + 1))) := by
  suffices h : ∀ used, (cumulative_eps_from used tr).get? i =
      some (used + eps_of_trace (tr.take (i + 1))) by
    simpa [cumulative_eps] using h 0
  induction tr generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a tr ih =>
    intro used
    cases i with
    | zero => rfl
    | succ i =>
      change (cumulative_eps_from (used + eps_cost a) tr).get? i =
        some (used + (eps_cost a + eps_of_trace (tr.take (i + 1))))
      rw [ih i (Nat.lt_of_succ_lt_succ hi), Nat.add_assoc]

theorem eps_take_mono (tr : List Action) (i j : Nat) (h : i ≤ j) :
    eps_of_trace (tr.take i) ≤ eps_of_trace (tr.take j) := by
  induction tr generalizing i j with
  | nil => simp [eps_of_trace]
  | cons a tr ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero i h)
      | succ j => exact Nat.add_le_add_left (ih i j (Nat.le_of_succ_le_succ h)) (eps_cost a)

theorem thm_cumulative_eps_monotone (tr : List Action) (i j : Nat) (hij : i < j)
    (hj : j < (cumulative_eps tr).length) :
    (cumulative_eps tr).get ⟨i, Nat.lt_trans hij hj⟩ ≤ (cumulative_eps tr).get ⟨j, hj⟩ := by
  have atIndex (n : Nat) (h : n < (cumulative_eps tr).length) :
      (cumulative_eps tr).get ⟨n, h⟩ = eps_of_trace (tr.take (n + 1)) := by
    have eq := cumulative_eps_at tr n (by rwa [cumulative_eps_length] at h)
    rw [List.get?_eq_get h] at eq
    exact Option.some.inj eq
  rw [atIndex, atIndex]
  exact eps_take_mono tr _ _ (Nat.succ_le_succ (Nat.le_of_lt hij))

/-- The legacy per-action dollar limit does not constrain the number of actions. -/
def budget_implies_privacy (tr : List Action) : Prop :=
  budget_ok_default tr → privacy_ok tr

/-- A sufficient link between the two cumulative budgets is at least 15 dollars
per privacy unit in aggregate. It is an additional assumption on the trace. -/
theorem thm_budget_implies_privacy (tr : List Action)
    (linked : 15 * eps_of_trace tr ≤ total_spend tr)
    (budget : budget_ok defaultBudgetCfg tr) : privacy_ok tr := by
  have bound : total_spend tr ≤ 300 := (budget_ok_iff _ _).mp budget
  unfold privacy_ok ε_max
  omega

theorem zero_spend_counterexample :
    let tr := List.replicate 21 (Action.LogSpend 0)
    total_spend tr = 0 ∧ budget_ok defaultBudgetCfg tr ∧
      budget_ok_default tr ∧ ¬ privacy_ok tr ∧ ¬ budget_implies_privacy tr := by
  let tr := List.replicate 21 (Action.LogSpend 0)
  have single : budget_ok_default tr := by
    simp [tr, List.replicate, budget_ok_default]
  have over : ¬ privacy_ok tr := by
    change ¬ (21 ≤ 20)
    decide
  exact ⟨rfl, (budget_ok_iff _ _).mpr (Nat.zero_le _), single, over, fun h => over (h single)⟩

/-- Legacy name for the accounting predicate only. -/
def DP_ok (tr : List Action) : Prop :=
  privacy_ok tr ∧ ∀ a ∈ tr, 0 ≤ eps_cost a

theorem thm_DP_ok (tr : List Action) (admitted : admit_eps_from 0 tr = true) :
    DP_ok tr := by
  rw [admit_eps_from_iff, Nat.zero_add] at admitted
  exact ⟨admitted, fun _ _ => Nat.zero_le _⟩

theorem thm_DP_ok_implies_eps_bound (tr : List Action) (h : DP_ok tr) :
    eps_of_trace tr ≤ ε_max := h.1

end Fabric
