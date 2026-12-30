-- SPDX-License-Identifier: Apache-2.0
import Runtime.GrantLedger

/-!
Request binding, committed reservation and publication. Verification outcomes
are inputs from the trusted verifier. This does not model signature algorithms,
serialization, network delivery, distributed consensus or service availability.
-/
namespace PF.Runtime.Signing
open PF.Runtime.GrantLedger

structure Context where
  pod : String
  policy : String
  keyId : String
  payloadDigest : String
  deriving DecidableEq

structure Request where
  grant : Grant
  issuerVerified : Bool
  audience : String
  signedFields : Context
  envelopePod : String
  envelopePolicy : String
  envelopeTime : Int
  checkedAt : Int
  lockedAt : Int

def authorized (expected : Context) (r : Request) : Bool :=
  r.issuerVerified &&
  r.audience == "provability-fabric/kms/sign/v1" &&
  r.signedFields == expected &&
  r.envelopePod == r.signedFields.pod &&
  r.envelopePolicy == r.signedFields.policy &&
  r.envelopeTime == r.grant.issued &&
  decide (r.grant.issued ≤ r.checkedAt ∧ r.checkedAt < r.grant.issued + window)

inductive Commit where
  | aborted
  | persistedWithoutAck
  | acknowledged

/-- Only acknowledged transactions can trigger provider I/O. If an
acknowledgement was lost, conservatively retain the committed state. -/
def dispatch (cap : Nat) (s : Ledger) (expected : Context) (r : Request)
    (commit : Commit) : Ledger × Bool :=
  if authorized expected r then
    match commit with
    | .aborted => (s, false)
    | .persistedWithoutAck => ((reserve cap s r.lockedAt r.grant).1, false)
    | .acknowledged => reserve cap s r.lockedAt r.grant
  else (s, false)

theorem binding (expected : Context) (r : Request) (h : authorized expected r = true) :
    r.issuerVerified = true ∧ r.audience = "provability-fabric/kms/sign/v1" ∧
    r.signedFields = expected ∧ r.envelopePod = expected.pod ∧
    r.envelopePolicy = expected.policy ∧ r.envelopeTime = r.grant.issued ∧
    r.grant.issued ≤ r.checkedAt ∧ r.checkedAt < r.grant.issued + window := by
  simp [authorized] at h
  obtain ⟨⟨⟨⟨⟨⟨issuer, aud⟩, fields⟩, pod⟩, pol⟩, ts⟩, times⟩ := h
  subst expected
  exact ⟨issuer, aud, rfl, pod, pol, ts, times⟩

theorem dispatch_safe (cap : Nat) (s : Ledger) (c : Context) (r : Request) (ack : Commit)
    (h : (dispatch cap s c r ack).2 = true) :
    authorized c r = true ∧ ack = .acknowledged ∧
    Spent (dispatch cap s c r ack).1 r.grant ∧
    r.lockedAt - window < r.grant.issued ∧ r.grant.issued ≤ r.lockedAt := by
  cases auth : authorized c r with
  | false => simp [dispatch, auth] at h
  | true =>
    cases ack <;> simp [dispatch, auth] at h
    have result := admitted cap s r.lockedAt r.grant h
    simp [dispatch, auth, result.1, result.2.2]

theorem spent_persists (cap : Nat) (s : Ledger) (c : Context) (r : Request)
    (ack : Commit) (g : Grant) (h : Spent s g) :
    Spent (dispatch cap s c r ack).1 g := by
  unfold dispatch
  split
  · cases ack
    · exact h
    · exact preserved cap s r.lockedAt r.grant g h
    · exact preserved cap s r.lockedAt r.grant g h
  · exact h

theorem dispatch_once (cap : Nat) (s : Ledger) (c : Context) (r : Request)
    (ack : Commit) (h : Spent s r.grant) : (dispatch cap s c r ack).2 = false := by
  cases ack <;> simp [dispatch, replay_denied cap s r.lockedAt r.grant h] <;> split <;>
    simp [replay_denied cap s r.lockedAt r.grant h]

/-- At the watcher boundary, decoded is the already parsed provider response.
A failed attempt remains consumed even if the watcher rejects its result. -/
structure Reply where
  freshBefore : Bool
  freshAfter : Bool
  decoded : Bool
  providerSuccess : Bool
  verifiesUnder : Nat → Bool

def publish (called : Bool) (pin : Nat) (reply : Reply) : Bool :=
  reply.freshBefore && called && reply.providerSuccess && reply.freshAfter &&
  reply.decoded && reply.verifiesUnder pin

theorem stale_pin_denied (called : Bool) (pin : Nat) (reply : Reply)
    (h : reply.verifiesUnder pin = false) : publish called pin reply = false := by
  simp [publish, h]

theorem publication_safe (cap : Nat) (s : Ledger) (c : Context) (r : Request)
    (ack : Commit) (pin : Nat) (reply : Reply)
    (h : publish (dispatch cap s c r ack).2 pin reply = true) :
    r.signedFields = c ∧ r.issuerVerified = true ∧ ack = .acknowledged ∧
    Spent (dispatch cap s c r ack).1 r.grant ∧
    reply.freshBefore = true ∧ reply.freshAfter = true ∧ reply.verifiesUnder pin = true := by
  simp [publish] at h
  obtain ⟨⟨⟨⟨⟨before, called⟩, _⟩, after⟩, _⟩, valid⟩ := h
  obtain ⟨auth, confirmed, spent, _⟩ := dispatch_safe cap s c r ack called
  have bound := binding c r auth
  exact ⟨bound.2.2.1, bound.1, confirmed, spent, before, after, valid⟩

structure Attempt where
  context : Context
  request : Request
  ack : Commit
  pin : Nat
  reply : Reply

/-- Count provider invocations, including attempts that fail after dispatch.
Setting publishedOnly selects only the watcher's accepted results. -/
def history (cap : Nat) (publishedOnly : Bool) (s : Ledger) : List Attempt → List Grant
  | [] => []
  | a :: rest =>
    let result := dispatch cap s a.context a.request a.ack
    let tail := history cap publishedOnly result.1 rest
    if result.2 && (!publishedOnly || publish result.2 a.pin a.reply)
    then a.request.grant :: tail else tail

theorem excluded (cap : Nat) (mode : Bool) (s : Ledger) (g : Grant) (events : List Attempt)
    (h : Spent s g) : g ∉ history cap mode s events := by
  induction events generalizing s with
  | nil => simp [history]
  | cons a rest ih =>
    have later := ih _ (spent_persists cap s a.context a.request a.ack g h)
    simp only [history]
    split
    · rename_i yes
      intro mem
      rcases List.mem_cons.mp mem with eq | m
      · subst g
        simp [dispatch_once cap s a.context a.request a.ack h] at yes
      · exact later m
    · exact later

/-- Neither the call trace nor the publication trace can contain the same
grant twice, even if acknowledgements or provider responses are lost. -/
theorem history_unique (cap : Nat) (mode : Bool) (s : Ledger) (events : List Attempt) :
    Unique (history cap mode s events) := by
  induction events generalizing s with
  | nil => trivial
  | cons a rest ih =>
    simp only [history]
    split
    · rename_i yes
      have call := (Bool.and_eq_true _ _).mp yes
      have used := (dispatch_safe cap s a.context a.request a.ack call.1).2.2.1
      exact ⟨excluded cap mode _ _ rest used, ih _⟩
    · exact ih _

/-- Non-vacuity and failure consumption. In this example a successful
reissue after key rotation needs a distinct grant. -/
theorem cutover :
    let c : Context := ⟨"pod", "policy", "key", "payload"⟩
    let event := fun (t pin : Nat) =>
      Attempt.mk c ⟨⟨t,t⟩, true, "provability-fabric/kms/sign/v1", c, "pod", "policy",
        t, t, t⟩ .acknowledged pin ⟨true, true, true, true, fun k => k == 2⟩
    let events := [event 1 1, event 1 2, event 2 2]
    history 65536 false ⟨0, []⟩ events = [⟨1,1⟩, ⟨2,2⟩] ∧
    history 65536 true ⟨0, []⟩ events = [⟨2,2⟩] := by
  decide

end PF.Runtime.Signing
