/-
SPDX-License-Identifier: Apache-2.0
Decision model of PolicyAdapter.evaluate_action. The role evaluator, the
revocation lookup and the environment's shadow permission are inputs.
The current adapter context has no document witness or label derivation.
-/
namespace AdapterPolicy

structure Request where
  revoked : Bool
  validateEpoch : Bool
  epoch : Nat
  current : Nat
  document : Bool
  witness : Bool
  highAssurance : Bool
  permit : Bool
  shadow : Bool
  shadowEnabled : Bool

/-- Revocation and snapshot checks precede the mode switch. -/
def allowed (r : Request) : Bool :=
  if r.revoked then false
  else if r.validateEpoch && decide (r.epoch ≠ r.current) then false
  else if r.shadow && r.shadowEnabled then true
  else r.permit && !((r.witness || r.highAssurance) && r.document)

theorem allowed_iff (r : Request) :
    allowed r = true ↔ r.revoked = false ∧
      (r.validateEpoch = true → r.epoch = r.current) ∧
      ((r.shadow = true ∧ r.shadowEnabled = true) ∨
       (r.permit = true ∧ (r.document = true → r.witness = false ∧ r.highAssurance = false))) := by
  have noFlags (a b : Bool) : (a || b) = false ↔ a = false ∧ b = false := by
    cases a <;> cases b <;> decide
  by_cases epoch : r.epoch = r.current <;>
    cases h : r.revoked <;> cases v : r.validateEpoch <;>
    cases s : r.shadow <;> cases e : r.shadowEnabled <;>
    cases d : r.document <;>
    simp [allowed, epoch, h, v, s, e, d, noFlags]

theorem epoch_matches {r : Request} (ok : allowed r = true) (check : r.validateEpoch = true) :
    r.epoch = r.current :=
  ((allowed_iff r).mp ok).2.1 check

theorem revocation_denies {r : Request} (revoked : r.revoked = true) : allowed r = false := by
  simp [allowed, revoked]

theorem shadow_preserves_epoch {r : Request}
    (check : r.validateEpoch = true) (mismatch : r.epoch ≠ r.current) :
    allowed { r with shadow := true, shadowEnabled := true } = false := by
  simp [allowed, check, mismatch]

theorem field_evidence_required {r : Request}
    (doc : r.document = true) (required : r.witness = true ∨ r.highAssurance = true)
    (ok : allowed r = true) : r.shadow = true ∧ r.shadowEnabled = true := by
  rcases ((allowed_iff r).mp ok).2.2 with shadow | regular
  · exact shadow
  · obtain ⟨hw, hh⟩ := regular.2 doc
    simp [hw, hh] at required

end AdapterPolicy
