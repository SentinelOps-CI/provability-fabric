-- SPDX-License-Identifier: Apache-2.0
-- Abstract conjunction contract; inputs must be established by trusted verifiers.
namespace PF.Runtime.ReleaseEvidence

inductive Obligation where
  | noninterference | slo | evidenceCompleteness | securityMetrics
  | dependencies | nativeQualification | formalQualification
  | externalTestbed | artifactProvenance

def required : List Obligation :=
  [.noninterference, .slo, .evidenceCompleteness, .securityMetrics,
   .dependencies, .nativeQualification, .formalQualification,
   .externalTestbed, .artifactProvenance]

structure Checks where
  producerAuthenticated : Bool
  releaseBound : Bool
  policyBound : Bool
  runBound : Bool
  fresh : Bool
  observed : Bool
  passed : Bool
  independentlyVerified : Bool

def valid (c : Checks) : Bool :=
  c.producerAuthenticated && c.releaseBound && c.policyBound &&
  c.runBound && c.fresh && c.observed && c.passed && c.independentlyVerified

def allValid (e : Obligation → Checks) : List Obligation → Bool
  | [] => true
  | o :: rest => valid (e o) && allValid e rest

def approve (coverage : Bool) (e : Obligation → Checks) : Bool :=
  coverage && allValid e required

theorem valid_iff (c : Checks) :
    valid c = true ↔
    c.producerAuthenticated = true ∧ c.releaseBound = true ∧
    c.policyBound = true ∧ c.runBound = true ∧ c.fresh = true ∧
    c.observed = true ∧ c.passed = true ∧ c.independentlyVerified = true := by
  simp [valid, Bool.and_eq_true, and_assoc]

theorem allValid_iff (e : Obligation → Checks) (xs : List Obligation) :
    allValid e xs = true ↔ ∀ o, o ∈ xs → valid (e o) = true := by
  induction xs with
  | nil => simp [allValid]
  | cons first rest ih =>
    constructor
    · intro h o hm
      have hs : valid (e first) = true ∧ allValid e rest = true := by
        simpa [allValid, Bool.and_eq_true] using h
      have hm' : o = first ∨ o ∈ rest := by
        simpa only [List.mem_cons] using hm
      cases hm' with
      | inl eq => simpa [eq] using hs.1
      | inr tail => exact (ih.mp hs.2) o tail
    · intro h
      have h1 := h first (by simp)
      have h2 := ih.mpr (fun o hm => h o (by simp [hm]))
      simp [allValid, h1, h2]

theorem approval_sound (coverage : Bool) (e : Obligation → Checks)
    (h : approve coverage e = true) :
    coverage = true ∧ ∀ o, o ∈ required → valid (e o) = true := by
  have hs : coverage = true ∧ allValid e required = true := by
    simpa [approve, Bool.and_eq_true] using h
  exact ⟨hs.1, (allValid_iff e required).mp hs.2⟩

theorem approval_complete (coverage : Bool) (e : Obligation → Checks)
    (hc : coverage = true) (h : ∀ o, o ∈ required → valid (e o) = true) :
    approve coverage e = true := by
  have hv := (allValid_iff e required).mpr h
  simp [approve, hc, hv]

theorem missing_coverage_rejects (e : Obligation → Checks) :
    approve false e = false := by rfl

#print axioms valid_iff
#print axioms approval_sound
#print axioms approval_complete
#print axioms missing_coverage_rejects

end PF.Runtime.ReleaseEvidence
