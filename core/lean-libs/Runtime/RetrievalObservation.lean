/-
SPDX-License-Identifier: Apache-2.0
Finite observation contract for the disposable retrieval HTTP fixture.
Receipt verification is an external input, not a modeled cryptographic proof.
-/

namespace PF.Runtime.RetrievalObservation

/-- Masks encode the three allowed document identities; 3 is both tenant A
documents and 4 is the tenant B document. Case 2 is a forbidden request. -/
def accepts (c status mask : Nat) (receipt : Bool) : Bool :=
  match c with
  | 0 => decide (status = 200 ∧ mask = 3 ∧ receipt = true)
  | 1 => decide (status = 200 ∧ mask = 4 ∧ receipt = true)
  | 2 => decide (status = 403 ∧ mask = 0 ∧ receipt = false)
  | 3 => decide (status = 200 ∧ mask = 3 ∧ receipt = true)
  | _ => false

theorem tenant_a_exact (status mask : Nat) (receipt : Bool)
    (h : accepts 0 status mask receipt = true) :
    status = 200 ∧ mask = 3 ∧ receipt = true := by
  simpa [accepts] using h

theorem tenant_b_exact (status mask : Nat) (receipt : Bool)
    (h : accepts 1 status mask receipt = true) :
    status = 200 ∧ mask = 4 ∧ receipt = true := by
  simpa [accepts] using h

theorem forbidden_empty (status mask : Nat) (receipt : Bool)
    (h : accepts 2 status mask receipt = true) :
    status = 403 ∧ mask = 0 ∧ receipt = false := by
  simpa [accepts] using h

theorem repeat_exact (status mask : Nat) (receipt : Bool)
    (h : accepts 3 status mask receipt = true) :
    status = 200 ∧ mask = 3 ∧ receipt = true := by
  simpa [accepts] using h

theorem accepted_repeat_same_documents
    (s₁ m₁ s₂ m₂ : Nat) (r₁ r₂ : Bool)
    (h₁ : accepts 0 s₁ m₁ r₁ = true) (h₂ : accepts 3 s₂ m₂ r₂ = true) :
    m₁ = m₂ :=
  (tenant_a_exact s₁ m₁ r₁ h₁).2.1.trans (repeat_exact s₂ m₂ r₂ h₂).2.1.symm

#print axioms tenant_a_exact
#print axioms tenant_b_exact
#print axioms forbidden_empty
#print axioms repeat_exact
#print axioms accepted_repeat_same_documents

end PF.Runtime.RetrievalObservation

/-- Enumerate the bounded reference domain, including invalid case/mask/status. -/
def main : IO Unit := do
  for c in List.range 5 do
    for status in [0, 200, 400, 403, 500] do
      for mask in List.range 9 do
        for receipt in [false, true] do
          let verdict := PF.Runtime.RetrievalObservation.accepts c status mask receipt
          IO.println s!"OBS,{c},{status},{mask},{if receipt then 1 else 0},{if verdict then 1 else 0}"
