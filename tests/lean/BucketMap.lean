/-
SPDX-License-Identifier: Apache-2.0
Sequential semantics inside a bucket lock. Equality is lawful, hashing is a
function of the key for the map lifetime, and the initial map is empty.
-/
namespace BucketMap
variable {K V : Type} [DecidableEq K]

abbrev Bucket (K V : Type) := List (K × V)

def find (key : K) : Bucket K V → Option V
  | [] => none
  | (k, v) :: rest => if k = key then some v else find key rest

def put (key : K) (value : V) : Bucket K V → Bucket K V
  | [] => [(key, value)]
  | (k, v) :: rest =>
    if k = key then (k, value) :: rest else (k, v) :: put key value rest

def erase (key : K) : Bucket K V → Bucket K V
  | [] => []
  | (k, v) :: rest => if k = key then rest else (k, v) :: erase key rest

theorem read_after_put (xs : Bucket K V) (key : K) (value : V) :
    find key (put key value xs) = some value := by
  induction xs with
  | nil => simp [put, find]
  | cons pair xs ih =>
    obtain ⟨k, v⟩ := pair
    by_cases h : k = key <;> simp [put, find, h, ih]

theorem collision_put (xs : Bucket K V) (key other : K) (value : V) (ne : key ≠ other) :
    find other (put key value xs) = find other xs := by
  induction xs with
  | nil => simp [put, find, ne]
  | cons pair xs ih =>
    obtain ⟨k, v⟩ := pair
    by_cases h : k = key <;> simp [put, find, h, ih, ne]

theorem collision_erase (xs : Bucket K V) (key other : K) (ne : key ≠ other) :
    find other (erase key xs) = find other xs := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨k, v⟩ := pair
    by_cases h : k = key <;> simp [erase, find, h, ih, ne]

/-- Every bucket reachable from empty by updates and removals. -/
inductive Reachable : Bucket K V → Prop where
  | empty : Reachable []
  | insert {xs} (key : K) (v : V) : Reachable xs → Reachable (put key v xs)
  | remove {xs} (key : K) : Reachable xs → Reachable (erase key xs)

theorem erase_put (xs : Bucket K V) (key : K) (v : V) :
    erase key (put key v xs) = erase key xs := by
  induction xs with
  | nil => simp [put, erase]
  | cons pair xs ih =>
    obtain ⟨k, old⟩ := pair
    by_cases h : k = key <;> simp [put, erase, h, ih]

def count (key : K) : Bucket K V → Nat
  | [] => 0
  | (k, _) :: rest => (if k = key then 1 else 0) + count key rest

theorem count_put (xs : Bucket K V) (key other : K) (v : V) :
    count other (put key v xs) = if key = other then max 1 (count other xs)
      else count other xs := by
  induction xs with
  | nil => by_cases h : key = other <;> simp [count, put, h]
  | cons pair xs ih =>
    obtain ⟨k, old⟩ := pair
    by_cases h : k = key <;> by_cases he : key = other <;>
      simp_all [put, count] <;> omega

theorem count_erase (xs : Bucket K V) (key other : K) :
    count other (erase key xs) = if key = other then count other xs - 1
      else count other xs := by
  induction xs with
  | nil => simp [count, erase]
  | cons pair xs ih =>
    obtain ⟨k, old⟩ := pair
    by_cases h : k = key <;> by_cases he : key = other <;>
      simp_all [erase, count] <;> omega

theorem unique {xs : Bucket K V} (h : Reachable xs) (key : K) : count key xs ≤ 1 := by
  induction h with
  | empty => simp [count]
  | insert k v _ ih => rw [count_put]; split <;> omega
  | remove k _ ih => rw [count_erase]; split <;> omega

theorem absent (xs : Bucket K V) (key : K) (h : count key xs = 0) :
    find key xs = none := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨k, v⟩ := pair
    by_cases he : k = key <;> simp [count, find, he] at h ⊢
    all_goals first | omega | exact ih h

theorem read_after_erase {xs : Bucket K V} (h : Reachable xs) (key : K) :
    find key (erase key xs) = none := by
  apply absent
  have := unique h key
  rw [count_erase, if_pos rfl]
  omega

/-- All operations use the same routing function, including after a key is copied. -/
theorem routed_lookup (route : K → Nat) (table : Nat → Bucket K V)
    (key copy : K) (v : V) (same : key = copy) :
    let updated := fun i => if i = route key then put key v (table i) else table i
    find copy (updated (route copy)) = some v := by
  subst copy
  simp [read_after_put]

end BucketMap
