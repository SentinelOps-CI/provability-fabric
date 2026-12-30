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

namespace PF.Runtime

/-- Scheduler event with priority and timestamp -/
structure SchedulerEvent where
  (id : String)
  (priority : Nat)
  (timestamp : Nat)
  (payload : String)

/-- Scheduler state -/
structure SchedulerState where
  (events : List SchedulerEvent)
  (current_time : Nat)
  (session_id : String)

/-- SGEQ (Specific Event Queue) scheduler -/
structure SGEQScheduler where
  (state : SchedulerState)
  (merge_rule : SchedulerEvent → SchedulerEvent → Bool)

/-- Two-queue variant scheduler -/
structure TwoQueueScheduler where
  (high_priority : List SchedulerEvent)
  (low_priority : List SchedulerEvent)
  (current_time : Nat)
  (merge_rule : SchedulerEvent → SchedulerEvent → Bool)

/-- Larger priority first, then earlier timestamp. Equal keys retain
their arrival order in this list model. No user merge rule is assumed. -/
abbrev SchedulerEvent.before (x y : SchedulerEvent) : Prop :=
  x.priority > y.priority ∨ (x.priority = y.priority ∧ x.timestamp ≤ y.timestamp)

theorem scheduler_before_transitive {x y z : SchedulerEvent}
    (xy : x.before y) (yz : y.before z) : x.before z := by
  unfold SchedulerEvent.before at *
  omega

private def insertEvent (x : SchedulerEvent) : List SchedulerEvent → List SchedulerEvent
  | [] => [x]
  | y :: ys => if x.before y then x :: y :: ys else y :: insertEvent x ys

/-- Stable priority ordering of a finite event list. -/
def linearize_events : List SchedulerEvent → List SchedulerEvent
  | [] => []
  | x :: xs => insertEvent x (linearize_events xs)

private theorem mem_insertEvent (e x : SchedulerEvent) (xs : List SchedulerEvent) :
    e ∈ insertEvent x xs ↔ e = x ∨ e ∈ xs := by
  induction xs with
  | nil => simp [insertEvent]
  | cons y ys ih =>
    rw [insertEvent]
    split <;> simp [ih, or_left_comm]

theorem linearize_mem (e : SchedulerEvent) (events : List SchedulerEvent) :
    e ∈ linearize_events events ↔ e ∈ events := by
  induction events with
  | nil => rfl
  | cons x xs ih => simp [linearize_events, mem_insertEvent, ih]

/-- Every head precedes every occurrence in its suffix. -/
def ScheduleOrdered : List SchedulerEvent → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.before y) ∧ ScheduleOrdered xs

private theorem insert_ordered (x : SchedulerEvent) {xs : List SchedulerEvent}
    (ordered : ScheduleOrdered xs) : ScheduleOrdered (insertEvent x xs) := by
  induction xs with
  | nil => simp [insertEvent, ScheduleOrdered]
  | cons y ys ih =>
    obtain ⟨first, rest⟩ := ordered
    rw [insertEvent]
    split
    · rename_i h
      refine ⟨?_, first, rest⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | hz
      · exact h
      · exact scheduler_before_transitive h (first z hz)
    · rename_i h
      refine ⟨?_, ih rest⟩
      intro z mem
      rcases (mem_insertEvent z x ys).mp mem with rfl | hz
      · unfold SchedulerEvent.before at *
        omega
      · exact first z hz

theorem sgeq_linearization_preserves_order (events : List SchedulerEvent) :
    ScheduleOrdered (linearize_events events) := by
  induction events with
  | nil => trivial
  | cons x xs ih => exact insert_ordered x ih

/-- Every pair of positions is ordered, even when event values repeat. -/
theorem linearize_index_order (events : List SchedulerEvent) {i j : Nat}
    {x y : SchedulerEvent} (ij : i < j)
    (hx : (linearize_events events).get? i = some x)
    (hy : (linearize_events events).get? j = some y) : x.before y := by
  have ordered := sgeq_linearization_preserves_order events
  generalize linearize_events events = result at ordered hx hy
  induction result generalizing i j with
  | nil => simp at hx
  | cons z zs ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ ij)
    | succ j =>
      cases i with
      | zero =>
        have eq : z = x := Option.some.inj hx
        subst z
        obtain ⟨h, rfl⟩ := List.get?_eq_some.mp (show zs.get? j = some y from hy)
        exact ordered.1 _ (List.get_mem zs j h)
      | succ i => exact ih (Nat.lt_of_succ_lt_succ ij) ordered.2 hx hy

/-- Projection retains full events, including IDs, payloads and duplicates. -/
def keyGroup (priority timestamp : Nat) (events : List SchedulerEvent) : List SchedulerEvent :=
  events.filter (fun e => decide (e.priority = priority ∧ e.timestamp = timestamp))

private theorem group_insert (p t : Nat) (x : SchedulerEvent) (xs : List SchedulerEvent) :
    keyGroup p t (insertEvent x xs) = keyGroup p t (x :: xs) := by
  unfold keyGroup
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [insertEvent]
    split
    · rfl
    · rename_i h
      rw [List.filter_cons, ih]
      by_cases hy : y.priority = p ∧ y.timestamp = t
      · have hx : ¬(x.priority = p ∧ x.timestamp = t) := by
          unfold SchedulerEvent.before at h
          omega
        simp [hx, hy]
      · simp [List.filter_cons, hy]

/-- Every equal-key subsequence is preserved exactly, including multiplicity. -/
theorem linearize_stable (p t : Nat) (events : List SchedulerEvent) :
    keyGroup p t (linearize_events events) = keyGroup p t events := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
    rw [linearize_events, group_insert]
    unfold keyGroup at *
    rw [List.filter_cons, ih, List.filter_cons]

private theorem same_members {xs ys : List SchedulerEvent}
    (groups : ∀ p t, keyGroup p t xs = keyGroup p t ys) (e : SchedulerEvent) :
    e ∈ xs ↔ e ∈ ys := by
  have eq := congrArg (fun es => e ∈ es) (groups e.priority e.timestamp)
  simpa [keyGroup, List.mem_filter] using eq

/-- Sortedness and the input's tie groups determine the result uniquely. -/
theorem scheduler_deterministic (events result : List SchedulerEvent)
    (ordered : ScheduleOrdered result)
    (stable : ∀ p t, keyGroup p t result = keyGroup p t events) :
    result = linearize_events events := by
  have unique (xs ys : List SchedulerEvent) (left : ScheduleOrdered xs)
      (right : ScheduleOrdered ys) (same : ∀ p t, keyGroup p t xs = keyGroup p t ys) :
      xs = ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => exact False.elim (List.not_mem_nil y ((same_members same y).mpr (.head _)))
    | cons x xs ih =>
      cases ys with
      | nil => exact False.elim (List.not_mem_nil x ((same_members same x).mp (.head _)))
      | cons y ys =>
        have xy : x.before y := by
          rcases List.mem_cons.mp ((same_members same y).mpr (.head _)) with rfl | h
          · exact .inr ⟨rfl, Nat.le_refl _⟩
          · exact left.1 y h
        have yx : y.before x := by
          rcases List.mem_cons.mp ((same_members same x).mp (.head _)) with rfl | h
          · exact .inr ⟨rfl, Nat.le_refl _⟩
          · exact right.1 x h
        have key : y.priority = x.priority ∧ y.timestamp = x.timestamp := by
          unfold SchedulerEvent.before at xy yx
          omega
        have eq := same x.priority x.timestamp
        simp [keyGroup, key] at eq
        have heads : x = y := eq.1
        subst y
        apply congrArg (List.cons x)
        apply ih ys left.2 right.2
        intro p t
        have groups := same p t
        unfold keyGroup at *
        by_cases h : x.priority = p ∧ x.timestamp = t <;> simpa [h] using groups
  apply unique result _ ordered (sgeq_linearization_preserves_order events)
  intro p t
  rw [stable, linearize_stable]

/-- Concatenation preserves the index of each occurrence within either
input queue, shifting low-priority positions by the high queue length. -/
theorem two_queue_fifo_preservation (scheduler : TwoQueueScheduler) :
    let merged := scheduler.high_priority ++ scheduler.low_priority
    (∀ i, i < scheduler.high_priority.length → merged.get? i = scheduler.high_priority.get? i) ∧
    (∀ j, merged.get? (scheduler.high_priority.length + j) = scheduler.low_priority.get? j) := by
  refine ⟨fun _ h => List.get?_append h, ?_⟩
  intro j
  rw [List.get?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Selection by the supplied text prefix alone. This makes no claim
about identity, authorization or non-interference between sessions. -/
def session_events (scheduler : SGEQScheduler) (events : List SchedulerEvent) :=
  events.filter (fun e => e.id.startsWith scheduler.state.session_id)

theorem scheduler_session_filter (scheduler : SGEQScheduler) (events : List SchedulerEvent)
    (e : SchedulerEvent) :
    e ∈ session_events scheduler events ↔
      e ∈ events ∧ e.id.startsWith scheduler.state.session_id = true :=
  List.mem_filter

end PF.Runtime
