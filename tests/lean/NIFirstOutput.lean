/-
SPDX-License-Identifier: Apache-2.0
The sidecar stores one output per input label. This module models its
lookup and insertion semantics with a total function. The implementation
of hashing, equality and iteration in Rust remains outside this model.
-/
import Policy

namespace NIFirstOutput
open Fabric

abbrev Table := Label → Option Label

/-- Insertion into a vacant slot, retaining the first output otherwise. -/
def remember (table : Table) (p : NIPrefix) : Table :=
  fun key => if key = p.input_label then
    (table key).orElse (fun _ => some p.output_label)
  else table key

/-- Check the value returned by the insertion before visiting the suffix. -/
def scan (table : Table) : List NIPrefix → Bool
  | [] => true
  | p :: ps =>
    let updated := remember table p
    decide (updated p.input_label = some p.output_label) && scan updated ps

def agrees (table : Table) (p : NIPrefix) : Prop :=
  table p.input_label = none ∨ table p.input_label = some p.output_label

def coherent (ps : List NIPrefix) : Prop :=
  ∀ p q, p ∈ ps → q ∈ ps → p.input_label = q.input_label → p.output_label = q.output_label

private theorem remember_iff (table : Table) (p : NIPrefix) :
    remember table p p.input_label = some p.output_label ↔ agrees table p := by
  cases h : table p.input_label <;> simp [remember, agrees, h, Option.orElse]

/-- The suffix must agree with the prior bindings as well as with itself.
This accounts for duplicate inputs both within and across processed chunks. -/
theorem scan_iff (table : Table) (ps : List NIPrefix) :
    scan table ps = true ↔ (∀ p ∈ ps, agrees table p) ∧ coherent ps := by
  induction ps generalizing table with
  | nil => simp [scan, coherent]
  | cons p ps ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨entry, tail, pairs⟩
      have head := (remember_iff table p).mp entry
      have same : ∀ q ∈ ps, p.input_label = q.input_label → p.output_label = q.output_label := by
        intro q hq h
        have ok := tail q hq
        simpa [agrees, ← h, entry] using ok
      constructor
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | mem
        · exact head
        · by_cases h : q.input_label = p.input_label
          · simpa [agrees, h, ← same q mem h.symm] using head
          · simpa [agrees, remember, h] using tail q mem
      · intro q r hq hr h
        rcases List.mem_cons.mp hq with rfl | hq' <;>
          rcases List.mem_cons.mp hr with rfl | hr'
        · rfl
        · exact same r hr' h
        · exact (same q hq' h.symm).symm
        · exact pairs q r hq' hr' h
    · rintro ⟨ok, pairs⟩
      have entry := (remember_iff table p).mpr (ok p (.head _))
      refine ⟨entry, ?_, fun q r hq hr => pairs q r (.tail _ hq) (.tail _ hr)⟩
      intro q hq
      by_cases h : q.input_label = p.input_label
      · have out := pairs q p (.tail _ hq) (.head _) h
        exact Or.inr (by rw [h, out, entry])
      · simpa [agrees, remember, h] using ok q (.tail _ hq)

/-- Fuse the per-prefix guard and map check in the same traversal. -/
def visit (table : Table) (guard : NIPrefix → Bool) : List NIPrefix → Bool
  | [] => true
  | p :: ps =>
    let updated := remember table p
    guard p && decide (updated p.input_label = some p.output_label) && visit updated guard ps

private theorem visit_eq (table : Table) (guard : NIPrefix → Bool) (ps : List NIPrefix) :
    visit table guard ps = (ps.all guard && scan table ps) := by
  induction ps generalizing table with
  | nil => rfl
  | cons p ps ih =>
    simp only [visit, ih, List.all_cons, scan]
    rw [Bool.and_assoc, Bool.and_assoc (guard p) (ps.all guard), Bool.and_left_comm _ (ps.all guard)]

/-- Abstract one-pass version of the monitor's check, starting with an
empty map and testing the recorded event bounds as in the reference. -/
def check (monitor : NIMonitor) (ps : List NIPrefix) : Bool :=
  decide (monitor.active_sessions.length > 0) &&
  decide (monitor.violation_count < 1000) &&
  visit (fun _ => none) (fun p => p.input_label.flowsTo p.output_label && p.within_bounds) ps

theorem check_eq (monitor : NIMonitor) (ps : List NIPrefix) :
    check monitor ps = monitor.check_prefixes ps := by
  rw [check, visit_eq, ← Bool.and_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [NIMonitor.check_prefixes, Bool.and_eq_true, scan_iff, List.all_eq_true,
    decide_eq_true_eq]
  simp only [agrees, true_or, implies_true, true_and, coherent]
  exact and_congr_right fun _ =>
    ⟨fun h p hp q hq => h p q hp hq, fun h p q hp hq => h p hp q hq⟩

/-- In particular, the outcome is independent of the order in which the map
yields the supplied prefixes. Even repeating a prefix leaves it unchanged. -/
theorem check_order_independent (monitor : NIMonitor) {xs ys : List NIPrefix}
    (same : ∀ p, p ∈ xs ↔ p ∈ ys) : check monitor xs = check monitor ys := by
  rw [check_eq, check_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [NIMonitor.check_prefixes, Bool.and_eq_true, List.all_eq_true, same]

end NIFirstOutput
