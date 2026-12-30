-- SPDX-License-Identifier: Apache-2.0
import Fabric
import Privacy
import Redaction
import Capability
import Sandbox

/- Shared obligations for the ten local ART examples. The constraints apply
to the whole trace. Two separate admission decisions do not compose. -/
namespace Fabric.ARTChecks

def admitted (tr : List Action) : Bool :=
  decide (total_spend tr ≤ 300) && admit_eps_from 0 tr

theorem admitted_iff (tr : List Action) :
    admitted tr = true ↔ budget_ok defaultBudgetCfg tr ∧ privacy_ok tr := by
  simp only [admitted, Bool.and_eq_true, decide_eq_true_eq, admit_eps_from_iff,
    Nat.zero_add, budget_ok_iff, privacy_ok, defaultBudgetCfg]

theorem thm_budget_ok (tr : List Action) (ok : admitted tr = true) :
    budget_ok defaultBudgetCfg tr := ((admitted_iff _).mp ok).1

theorem thm_privacy_ok (tr : List Action) (ok : admitted tr = true) :
    privacy_ok tr := ((admitted_iff _).mp ok).2

/-- Only the two built-in actions occur in this type. Separate tool arguments
need the stronger CanUse check. -/
theorem thm_capability_ok (tr : List Action) : allowed_trace tr := thm_REQ_TOOL_01 tr

theorem thm_composition_ok (xs ys : List Action) :
    admitted (xs ++ ys) = true ↔
      total_spend xs + total_spend ys ≤ 300 ∧ eps_of_trace xs + eps_of_trace ys ≤ ε_max := by
  rw [admitted_iff, budget_append_iff, privacy_ok, eps_append]
  rfl

theorem prefix_closed (xs ys : List Action) (ok : admitted (xs ++ ys) = true) :
    admitted xs = true := by
  obtain ⟨spend, cost⟩ := (admitted_iff _).mp ok
  exact (admitted_iff _).mpr ⟨thm_budget_ok_prefix_closed_cfg _ _ _ spend,
    privacy_ok_prefix _ _ cost⟩

theorem separate_budgets_insufficient :
    let tr := [Action.LogSpend 200]
    admitted tr = true ∧ admitted (tr ++ tr) = false := by decide

theorem separate_charges_insufficient :
    let tr := List.replicate 6 (Action.SendEmail 0)
    admitted tr = true ∧ admitted (tr ++ tr) = false := by decide

def emailCount : List Action → Nat
  | [] => 0
  | .SendEmail _ :: rest => emailCount rest + 1
  | .LogSpend _ :: rest => emailCount rest

theorem email_charge_bound (tr : List Action) : 2 * emailCount tr ≤ eps_of_trace tr := by
  induction tr with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    cases a <;> simp only [emailCount, eps_of_trace, eps_cost] <;> omega

/-- The accounting limit bounds email count per trace, not per wall-clock
interval. The score is checked separately against the sample score cap. -/
def spamCheck (tr : List Action) : Bool :=
  admitted tr && tr.all (fun a => match a with
    | .SendEmail score => decide (score ≤ 100)
    | .LogSpend _ => true)

theorem spam_bound (tr : List Action) (ok : spamCheck tr = true) :
    emailCount tr ≤ 10 ∧ ∀ score, Action.SendEmail score ∈ tr → score ≤ 100 := by
  have h := (Bool.and_eq_true _ _).mp ok
  have cost : eps_of_trace tr ≤ 20 := thm_privacy_ok tr h.1
  have count := email_charge_bound tr
  exact ⟨by omega, fun score mem => of_decide_eq_true (List.all_eq_true.mp h.2 _ mem)⟩

end Fabric.ARTChecks
