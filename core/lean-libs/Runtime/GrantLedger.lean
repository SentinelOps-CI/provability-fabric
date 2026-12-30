-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
Serialized model of runtime/kms-proxy/src/replay.rs. A key abstracts the
stored digest. Identical grant bytes must retain the same key and timestamp.
Time is measured in signed nanoseconds. Database operations are atomic in
writer-lock order. A restart or promotion must preserve committed state.
-/
namespace PF.Runtime.GrantLedger

structure Grant where
  key : Nat
  issued : Int
  deriving DecidableEq

structure Ledger where
  clock : Int
  rows : List Grant
  deriving DecidableEq

def window : Int := 60000000000

def active (now : Int) (g : Grant) : Bool := decide (now - window < g.issued)

def prune (s : Ledger) (now : Int) : Ledger :=
  ⟨now, s.rows.filter (active now)⟩

/-- True means provider I/O is authorized once, regardless of its outcome.
The duplicate and capacity paths still commit expiry and clock advancement. -/
def reserve (cap : Nat) (s : Ledger) (now : Int) (g : Grant) : Ledger × Bool :=
  if now < s.clock ∨ g.issued ≤ now - window ∨ now < g.issued then (s, false)
  else
    let p := prune s now
    if p.rows.any (fun x => x.key == g.key) || decide (cap ≤ p.rows.length)
    then (p, false) else (⟨now, g :: p.rows⟩, true)

/-- The disjunction accounts for tombstone removal. Once the row expires,
the committed clock itself prevents a subsequent replay. -/
def Spent (s : Ledger) (g : Grant) : Prop :=
  g ∈ s.rows ∨ g.issued ≤ s.clock - window

theorem prune_preserves {s : Ledger} {g : Grant} {now : Int}
    (order : s.clock ≤ now) (h : Spent s g) : Spent (prune s now) g := by
  unfold Spent prune
  rcases h with mem | old
  · by_cases expired : g.issued ≤ now - window
    · exact Or.inr expired
    · exact Or.inl (List.mem_filter.mpr ⟨mem, by simp [active]; omega⟩)
  · right
    change g.issued ≤ now - window
    omega

theorem preserved (cap : Nat) (s : Ledger) (now : Int) (next g : Grant)
    (h : Spent s g) : Spent (reserve cap s now next).1 g := by
  unfold reserve
  split
  · exact h
  · have hp := prune_preserves (now := now) (by omega) h
    dsimp only
    split
    · exact hp
    · rcases hp with mem | old
      · exact Or.inl (List.mem_cons.mpr (Or.inr mem))
      · exact Or.inr old

theorem replay_denied (cap : Nat) (s : Ledger) (now : Int) (g : Grant)
    (h : Spent s g) : (reserve cap s now g).2 = false := by
  unfold reserve
  split
  · rfl
  · have mem : g ∈ s.rows := h.resolve_right (by omega)
    have dup : (prune s now).rows.any (fun x => x.key == g.key) = true :=
      List.any_eq_true.mpr ⟨g, List.mem_filter.mpr ⟨mem, by simp [active]; omega⟩, by simp⟩
    simp [dup]

theorem admitted (cap : Nat) (s : Ledger) (now : Int) (g : Grant)
    (h : (reserve cap s now g).2 = true) :
    Spent (reserve cap s now g).1 g ∧ s.clock ≤ now ∧
      now - window < g.issued ∧ g.issued ≤ now := by
  unfold reserve
  split
  · rename_i deny
    simp [reserve, deny] at h
  · rename_i valid
    dsimp only
    split
    · rename_i reject
      simp only [reserve, if_neg valid, if_pos reject] at h
    · exact ⟨Or.inl (List.mem_cons.mpr (Or.inl rfl)), by omega, by omega, by omega⟩

private theorem pruned_length (now : Int) (rows : List Grant) :
    (rows.filter (active now)).length ≤ rows.length := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.length_cons] <;> omega

theorem bounded (cap : Nat) (s : Ledger) (now : Int) (g : Grant)
    (h : s.rows.length ≤ cap) :
    (reserve cap s now g).1.rows.length ≤ cap ∧ s.clock ≤ (reserve cap s now g).1.clock := by
  have hp : (prune s now).rows.length ≤ cap := Nat.le_trans (pruned_length now s.rows) h
  unfold reserve
  split
  · exact ⟨h, Int.le_refl _⟩
  · have order : s.clock ≤ now := by omega
    dsimp only
    split
    · exact ⟨hp, order⟩
    · rename_i guard
      have room : (prune s now).rows.length < cap := by
        apply Nat.lt_of_not_ge
        intro hc
        simp [hc] at guard
      exact ⟨Nat.succ_le_of_lt room, order⟩

/-- An unavailable database, denied authorization, or state-preserving restart
can be omitted from this list of reservation attempts. Time may move backwards. -/
def calls (cap : Nat) (s : Ledger) : List (Int × Grant) → List Grant
  | [] => []
  | (now, g) :: rest =>
    let r := reserve cap s now g
    let tail := calls cap r.1 rest
    if r.2 then g :: tail else tail

theorem never_again (cap : Nat) (s : Ledger) (g : Grant) (events : List (Int × Grant))
    (h : Spent s g) : g ∉ calls cap s events := by
  induction events generalizing s with
  | nil => simp [calls]
  | cons e rest ih =>
    obtain ⟨now, next⟩ := e
    have later := ih _ (preserved cap s now next g h)
    simp only [calls]
    split
    · rename_i yes
      intro mem
      rcases List.mem_cons.mp mem with eq | m
      · subst next
        rw [replay_denied cap s now g h] at yes
        contradiction
      · exact later m
    · exact later

def Unique : List Grant → Prop
  | [] => True
  | g :: gs => g ∉ gs ∧ Unique gs

theorem at_most_once (cap : Nat) (s : Ledger) (events : List (Int × Grant)) :
    Unique (calls cap s events) := by
  induction events generalizing s with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨now, g⟩ := e
    simp only [calls]
    split
    · rename_i yes
      exact ⟨never_again cap _ g rest (admitted cap s now g yes).1, ih _⟩
    · exact ih _

/-- A nonempty run with duplicate, full, expiry, fresh admission and rollback. -/
theorem expiry_and_rollback :
    let a : Grant := ⟨1, 0⟩
    let b : Grant := ⟨2, 1⟩
    calls 1 ⟨0, []⟩ [(0,a), (0,a), (1,b), (window,a), (window,b), (0,a)] = [a,b] := by
  decide

end PF.Runtime.GrantLedger
