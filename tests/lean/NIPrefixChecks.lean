/-
SPDX-License-Identifier: Apache-2.0
Boundary cases for the executable monitor on recorded snapshots.
-/
import Policy

namespace NIPrefixChecks
open Fabric

private def event (inputs outputs : List Label) : NIEvent :=
  ⟨"e", 0, "s", "u", "op", inputs, outputs, []⟩

private def mkPrefix (input output : Label) (events : List NIEvent) : NIPrefix :=
  ⟨"p", events, input, output, 0, 0⟩

private def valid : NIPrefix :=
  mkPrefix .Internal .Confidential
    [event [.Public, .Internal] [.Confidential], event [.Internal] [.Confidential, .Secret]]

theorem threshold :
    ({ testMonitor with violation_count := 999 }).check_prefixes [valid] = true ∧
    ({ testMonitor with violation_count := 1000 }).check_prefixes [valid] = false ∧
    ({ testMonitor with active_sessions := [] }).check_prefixes [] = false := by decide

theorem local_bounds :
    testMonitor.check_prefixes [mkPrefix .Internal .Confidential
      [event [.Public, .Secret] [.Secret]]] = false ∧
    testMonitor.check_prefixes [mkPrefix .Internal .Confidential
      [event [.Internal] [.Secret, .Public]]] = false ∧
    testMonitor.check_prefixes [mkPrefix .Secret .Public
      [event [.Secret] [.Public]]] = false := by decide

theorem coherence :
    testMonitor.check_prefixes [valid, { valid with prefix_id := "q" }] = true ∧
    testMonitor.check_prefixes [valid, { valid with prefix_id := "q", output_label := .Internal }]
      = false := by decide

end NIPrefixChecks
