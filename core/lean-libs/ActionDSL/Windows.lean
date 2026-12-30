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

namespace PF.ActionDSL

/-- Clock tolerance for rate limiting -/
abbrev ClockTolerance := Nat

/-- Time delta for sliding windows -/
abbrev TimeDelta := Nat

/-- Rate limit bound (count or bytes) -/
abbrev RateBound := Nat

/-- Timestamped event -/
structure TimedEvent where
  (timestamp : Nat)
  (count : Nat)

/-- Sliding window rate limiter -/
structure SlidingWindow where
  (key : String)
  (window_size : TimeDelta)
  (bound : RateBound)
  (tolerance : ClockTolerance)
  (events : List TimedEvent)

/-- Check if rate limit is satisfied with ε tolerance -/
def SlidingWindow.check (sw : SlidingWindow) (current_time : Nat) (count : Nat) : Bool :=
  let window_start := if current_time ≥ sw.window_size + sw.tolerance
                      then current_time - sw.window_size - sw.tolerance
                      else 0
  let relevant_events := sw.events.filter (fun evt => evt.timestamp ≥ window_start)
  let total_count := relevant_events.foldl (fun acc evt => acc + evt.count) 0
  total_count + count ≤ sw.bound

/-- Update sliding window with new event -/
def SlidingWindow.update (sw : SlidingWindow) (current_time : Nat) (count : Nat) : SlidingWindow :=
  { sw with events := { timestamp := current_time, count := count } :: sw.events }

/-- Clean old events from sliding window -/
def SlidingWindow.clean (sw : SlidingWindow) (current_time : Nat) : SlidingWindow :=
  let cutoff := if current_time ≥ sw.window_size + sw.tolerance
                then current_time - sw.window_size - sw.tolerance
                else 0
  let relevant_events := sw.events.filter (fun evt => evt.timestamp ≥ cutoff)
  { sw with events := relevant_events }

/-- Natural-number subtraction already saturates when the tolerated
window would begin before time zero. -/
private theorem window_start_eq (now width tolerance : Nat) :
    (if now ≥ width + tolerance then now - width - tolerance else 0) =
      now - width - tolerance := by
  split <;> omega

/-- Count exactly the events at or beyond the inclusive lower cutoff.
The implementation has no upper timestamp filter. -/
private def recent (cutoff : Nat) : List TimedEvent → Nat
  | [] => 0
  | e :: es =>
    if e.timestamp ≥ cutoff then e.count + recent cutoff es else recent cutoff es

private theorem recent_fold (cutoff : Nat) (es : List TimedEvent) (initial : Nat) :
    (es.filter (fun e => e.timestamp ≥ cutoff)).foldl (fun acc e => acc + e.count) initial =
      initial + recent cutoff es := by
  induction es generalizing initial with
  | nil => simp [recent]
  | cons e es ih =>
    by_cases h : e.timestamp ≥ cutoff <;>
      simp [List.filter, recent, h, ih, Nat.add_assoc]

private theorem check_iff (sw : SlidingWindow) (now count : Nat) :
    sw.check now count = true ↔
      recent (now - sw.window_size - sw.tolerance) sw.events + count ≤ sw.bound := by
  simp [SlidingWindow.check, window_start_eq, recent_fold]

private theorem recent_antitone {early late : Nat} (h : early ≤ late) (es : List TimedEvent) :
    recent late es ≤ recent early es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [recent]
    split <;> split <;> omega

/-- Raising the bound preserves acceptance for the same event history. -/
theorem sliding_window_monotone_bound (sw : SlidingWindow) (current_time count bound : Nat)
    (h_bound : sw.bound ≤ bound) (ok : sw.check current_time count = true) :
    ({ sw with bound := bound }).check current_time count = true := by
  rw [check_iff] at ok ⊢
  exact Nat.le_trans ok h_bound

/-- A wider tolerance counts more history. Acceptance under the wider
window implies acceptance with any smaller tolerance. -/
theorem sliding_window_tolerance (sw : SlidingWindow) (current_time count tolerance : Nat)
    (h_tolerance : tolerance ≤ sw.tolerance) (ok : sw.check current_time count = true) :
    ({ sw with tolerance := tolerance }).check current_time count = true := by
  rw [check_iff] at ok ⊢
  have earlier : current_time - sw.window_size - sw.tolerance ≤
      current_time - sw.window_size - tolerance := by omega
  exact Nat.le_trans (Nat.add_le_add_right (recent_antitone earlier sw.events) count) ok

/-- At the insertion timestamp the new event counts exactly once. -/
theorem sliding_window_update_iff (sw : SlidingWindow) (current_time added count : Nat) :
    (sw.update current_time added).check current_time count = true ↔
      sw.check current_time (added + count) = true := by
  have included : current_time ≥ current_time - sw.window_size - sw.tolerance := by omega
  simp only [check_iff, SlidingWindow.update, recent, if_pos included]
  omega

private theorem without_suffix (sw : SlidingWindow) (es : List TimedEvent) (now count : Nat)
    (ok : (es.foldl (fun acc e => acc.update e.timestamp e.count) sw).check now count = true) :
    sw.check now count = true := by
  induction es generalizing sw with
  | nil => exact ok
  | cons e es ih =>
    have prior := ih (sw.update e.timestamp e.count) ok
    simp only [check_iff, SlidingWindow.update, recent] at prior ⊢
    split at prior <;> omega

/-- Both queries use the same time and proposed count. No ordering
assumption on event timestamps is needed. -/
theorem sliding_window_prefix_closed (sw : SlidingWindow) (τ1 τ2 : List TimedEvent)
    (current_time count : Nat) :
    let sw1 := τ1.foldl (fun acc evt => acc.update evt.timestamp evt.count) sw
    let sw2 := τ2.foldl (fun acc evt => acc.update evt.timestamp evt.count) sw1
    sw2.check current_time count = true → sw1.check current_time count = true := by
  exact without_suffix _ τ2 current_time count

/-- A clock ahead by at most the tolerance still covers the ideal window
at the true time. Both queries use the same recorded timestamps. -/
theorem sliding_window_clock_skew_safe (sw : SlidingWindow) (current_time count skew : Nat)
    (h_skew : skew ≤ sw.tolerance) (ok : sw.check (current_time + skew) count = true) :
    ({ sw with tolerance := 0 }).check current_time count = true := by
  rw [check_iff] at ok ⊢
  have earlier : current_time + skew - sw.window_size - sw.tolerance ≤
      current_time - sw.window_size - 0 := by omega
  exact Nat.le_trans (Nat.add_le_add_right (recent_antitone earlier sw.events) count) ok

private theorem recent_filter {early late : Nat} (h : early ≤ late) (es : List TimedEvent) :
    recent late (es.filter (fun e => e.timestamp ≥ early)) = recent late es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.timestamp ≥ early
    · simp [List.filter, he, recent, ih]
    · have hl : ¬e.timestamp ≥ late := by omega
      simp [List.filter, he, hl, recent, ih]

/-- Cleaning preserves the decision at the cleanup time and all later
times, as long as the window size and tolerance remain unchanged. -/
theorem sliding_window_clean (sw : SlidingWindow) (current_time later count : Nat)
    (h_time : current_time ≤ later) :
    (sw.clean current_time).check later count = sw.check later count := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff, SlidingWindow.clean, window_start_eq]
  rw [recent_filter (by omega)]

end PF.ActionDSL
