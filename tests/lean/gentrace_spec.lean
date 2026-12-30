-- SPDX-License-Identifier: Apache-2.0
import ProofBench

namespace GenTraceSpec

open GenTrace ProofBench

def fixture : GenConfig := ⟨5, 3, some 42, 50⟩

theorem seeded_case : (traceAt fixture 3).actions =
    [.SendEmail 1, .LogSpend 200, .LogSpend 300] := by decide

theorem per_action_not_cumulative :
    let t : Trace := { actions := [.LogSpend 200, .LogSpend 101] }
    validActionProperty t = true ∧ resourceProperty t = false := by decide

def testTraceGeneration : IO Unit := do
  let lengths := (genTrace fixture).map fun t => t.actions.length
  unless lengths == [0, 1, 2, 3, 4, 5] do throw <| IO.userError "missing boundary length"
  unless (genTrace { fixture with maxTraceLength := 0 }).map (·.actions) == [[]] do
    throw <| IO.userError "zero bound"
  unless (casesFor { testCases := 0 }).isEmpty && (casesFor { testCases := 17 }).length == 17 do
    throw <| IO.userError "incorrect benchmark size"

def testBenchmarkCoverage : IO Unit := do
  let cases := casesFor {}
  unless distinctCount cases == 10000 do throw <| IO.userError "default fixture repetition"
  unless cases.any (fun t => validActionProperty t && !resourceProperty t) do
    throw <| IO.userError "missing cumulative-only rejection"
  unless cases.all deterministicProperty do throw <| IO.userError "spend replay disagrees"
  let emptyOnly := casesFor { maxTraceLength := 0, testCases := 36 }
  unless distinctCount emptyOnly == 18 && emptyOnly.all (fun t => t.actions.isEmpty) do
    throw <| IO.userError "incorrect zero-length domain"

def testShrinking : IO Unit := do
  let prop := fun t : Trace => decide (t.actions.length ≤ 2)
  let t := traceAt fixture 5
  let short := shrink t prop fixture
  unless !prop short && short.actions.length == 3 && prop (shrinkTrace short) do
    throw <| IO.userError "incorrect failing suffix"
  unless shrink t prop { fixture with maxShrinkAttempts := 0 } == t &&
      shrink t prop { fixture with maxShrinkAttempts := 1 } == shrinkTrace t do
    throw <| IO.userError "shrink fuel"

def testSeededGeneration : IO Unit := do
  let cases := genTrace fixture
  unless cases == genTrace ⟨5, 3, some 42, 50⟩ && cases != genTrace { fixture with seed := some 43 } do
    throw <| IO.userError "seed replay"

def testPropertyBasedTesting : IO Unit := do
  unless (findCounterexample deterministicProperty fixture).isNone &&
      findCounterexample resourceProperty fixture == some (traceAt fixture 3) do
    throw <| IO.userError "counterexample search"

def testCapabilityGeneration : IO Unit := do
  let t : Trace := { actions := [.SendEmail 1] }
  unless (genCapability fixture).map (fun c => capabilityProperty { t with capability := c }) ==
      [true, false, false] do throw <| IO.userError "tool permissions"

def testPrivacyGeneration : IO Unit := do
  unless (genPrivacyLevel fixture).map (fun l =>
      privacyProperty { actions := [.SendEmail 1], level := l }) == [true, false, false] do
    throw <| IO.userError "public email fixture"

def testSandboxGeneration : IO Unit := do
  unless (genSandboxConfig fixture).map (fun s =>
      sandboxProperty { actions := [], syscall := s }) == [true, false] do
    throw <| IO.userError "syscall permissions"

def main : IO Unit := do
  testTraceGeneration
  testBenchmarkCoverage
  testShrinking
  testSeededGeneration
  testPropertyBasedTesting
  testCapabilityGeneration
  testPrivacyGeneration
  testSandboxGeneration

end GenTraceSpec

def main : IO Unit := GenTraceSpec.main
