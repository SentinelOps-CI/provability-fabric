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

namespace PF.Delta

inductive SecurityLabel where
  | Public
  | Confidential (level : Nat)
  | Secret (compartment : String)
  | TopSecret (clearance : Nat)
  deriving DecidableEq

structure DeclassifyRule where
  from_label : SecurityLabel
  to_label : SecurityLabel
  condition : String
  justification : String

/-- A policy declares its own finite label set and ranking. Compartments need
not be comparable. A lower rank alone never authorizes a transition. -/
structure DeclassifyLattice where
  labels : List SecurityLabel
  can_declassify : SecurityLabel → SecurityLabel → Prop
  rank : SecurityLabel → Nat

inductive UniqueLabels : List SecurityLabel → Prop where
  | nil : UniqueLabels []
  | cons {x xs} : x ∉ xs → UniqueLabels xs → UniqueLabels (x :: xs)

/-- Strict descent is checked locally for each permitted step. Acyclicity
and asymmetry are consequences of these checks. -/
structure WellFormedLattice (lattice : DeclassifyLattice) : Prop where
  unique : UniqueLabels lattice.labels
  public_minimum : lattice.rank .Public = 0
  step : ∀ {a b}, lattice.can_declassify a b →
    a ∈ lattice.labels ∧ b ∈ lattice.labels ∧ lattice.rank b < lattice.rank a

/-- This predicate checks rule metadata. Interpreting a condition on an
actual request remains the responsibility of the policy evaluator. -/
def WellFormedDeclassifyRule (rule : DeclassifyRule) (lattice : DeclassifyLattice) : Prop :=
  lattice.can_declassify rule.from_label rule.to_label ∧
  rule.condition ≠ "" ∧ rule.justification ≠ ""

theorem declassification_preserves_security (lattice : DeclassifyLattice)
    (wf : WellFormedLattice lattice) (a b : SecurityLabel)
    (h : lattice.can_declassify a b) :
    lattice.rank b < lattice.rank a ∧ a ≠ b := by
  have smaller := (wf.step h).2.2
  refine ⟨smaller, ?_⟩
  intro eq
  subst b
  exact Nat.lt_irrefl _ smaller

theorem public_cannot_downgrade {lattice : DeclassifyLattice}
    (wf : WellFormedLattice lattice) (target : SecurityLabel) :
    ¬ lattice.can_declassify .Public target := by
  intro h
  have smaller := (wf.step h).2.2
  rw [wf.public_minimum] at smaller
  exact Nat.not_lt_zero _ smaller

/-- A finite nonempty sequence of individually permitted transitions. -/
inductive Chain (lattice : DeclassifyLattice) : SecurityLabel → SecurityLabel → Prop where
  | single {a b} : lattice.can_declassify a b → Chain lattice a b
  | extend {a b c} : Chain lattice a b → lattice.can_declassify b c → Chain lattice a c

theorem Chain.trans {lattice : DeclassifyLattice} {a b c : SecurityLabel}
    (ab : Chain lattice a b) (bc : Chain lattice b c) : Chain lattice a c := by
  induction bc with
  | single step => exact .extend ab step
  | extend _ step ih => exact .extend ih step

theorem Chain.strict_downgrade {lattice : DeclassifyLattice} {a b : SecurityLabel}
    (path : Chain lattice a b) (wf : WellFormedLattice lattice) :
    lattice.rank b < lattice.rank a := by
  induction path with
  | single step => exact (wf.step step).2.2
  | extend _ step ih => exact Nat.lt_trans (wf.step step).2.2 ih

theorem well_formed_lattice_no_cycles (lattice : DeclassifyLattice)
    (wf : WellFormedLattice lattice) : ¬ ∃ a, Chain lattice a a := by
  rintro ⟨a, path⟩
  exact Nat.lt_irrefl _ (path.strict_downgrade wf)

theorem declassification_asymmetric (lattice : DeclassifyLattice)
    (wf : WellFormedLattice lattice) (a b : SecurityLabel)
    (forward : lattice.can_declassify a b) : ¬ lattice.can_declassify b a := by
  intro reverse
  exact well_formed_lattice_no_cycles lattice wf ⟨a, .extend (.single forward) reverse⟩

theorem declassification_antisymmetric (lattice : DeclassifyLattice)
    (wf : WellFormedLattice lattice) (a b : SecurityLabel)
    (forward : lattice.can_declassify a b) (reverse : lattice.can_declassify b a) :
    a = b :=
  False.elim (declassification_asymmetric lattice wf a b forward reverse)

/-- Optional closure of the policy's direct permissions on its declared labels.
A runtime may require distinct authorizations for each step. -/
def DeclassifyLattice.transitive (lattice : DeclassifyLattice) : Prop :=
  ∀ a b c, a ∈ lattice.labels → b ∈ lattice.labels → c ∈ lattice.labels →
    lattice.can_declassify a b → lattice.can_declassify b c → lattice.can_declassify a c

theorem declassification_transitive (lattice : DeclassifyLattice)
    (wf : WellFormedLattice lattice) (closed : lattice.transitive)
    (a b c : SecurityLabel) (ab : lattice.can_declassify a b)
    (bc : lattice.can_declassify b c) : lattice.can_declassify a c :=
  closed a b c (wf.step ab).1 (wf.step ab).2.1 (wf.step bc).2.1 ab bc

theorem Chain.permitted_of_transitive {lattice : DeclassifyLattice} {a b : SecurityLabel}
    (path : Chain lattice a b) (wf : WellFormedLattice lattice)
    (closed : lattice.transitive) : lattice.can_declassify a b := by
  induction path with
  | single step => exact step
  | extend _ step ih => exact declassification_transitive lattice wf closed _ _ _ ih step

theorem well_formed_rules_respect_lattice (rule : DeclassifyRule)
    (lattice : DeclassifyLattice) (valid : WellFormedDeclassifyRule rule lattice)
    (wf : WellFormedLattice lattice) :
    lattice.can_declassify rule.from_label rule.to_label ∧
    rule.from_label ∈ lattice.labels ∧ rule.to_label ∈ lattice.labels ∧
    lattice.rank rule.to_label < lattice.rank rule.from_label :=
  ⟨valid.1, wf.step valid.1⟩

/-- A policy allowing two adjacent steps without granting a shortcut. -/
def sampleLattice : DeclassifyLattice where
  labels := [.Confidential 2, .Confidential 1, .Public]
  can_declassify a b :=
    (a = .Confidential 2 ∧ b = .Confidential 1) ∨ (a = .Confidential 1 ∧ b = .Public)
  rank a := if a = .Public then 0 else if a = .Confidential 1 then 1 else 2

def sampleRule : DeclassifyRule :=
  ⟨.Confidential 1, .Public, "approved", "release summary"⟩

theorem sample_well_formed : WellFormedLattice sampleLattice := by
  refine ⟨.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)), rfl, ?_⟩
  intro a b permitted
  rcases permitted with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem sample_rule_valid : WellFormedDeclassifyRule sampleRule sampleLattice :=
  ⟨.inr ⟨rfl, rfl⟩, by decide, by decide⟩

theorem sample_chain_without_shortcut :
    Chain sampleLattice (.Confidential 2) .Public ∧
    ¬ sampleLattice.can_declassify (.Confidential 2) .Public := by
  constructor
  · exact .extend (b := .Confidential 1) (.single (.inl ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩)
  · simp [sampleLattice]

theorem sample_not_transitive : ¬ sampleLattice.transitive := by
  intro closed
  exact sample_chain_without_shortcut.2
    (sample_chain_without_shortcut.1.permitted_of_transitive sample_well_formed closed)

end PF.Delta
