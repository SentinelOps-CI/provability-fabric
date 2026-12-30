/-
SPDX-License-Identifier: Apache-2.0
Export every pair of built-in levels and two custom names, covering both
outcomes of the equality check on custom labels.
-/
import Lean.Data.Json
import RolePolicy.Types

private def labels : List (String × Fabric.Label) :=
  [("public", .Public), ("internal", .Internal), ("confidential", .Confidential),
   ("secret", .Secret), ("custom:a", .Custom "a"), ("custom:b", .Custom "b")]

def main : IO Unit := do
  for (source, input) in labels do
    for (target, output) in labels do
      IO.println (Lean.Json.mkObj [
        ("source", Lean.toJson source), ("target", Lean.toJson target),
        ("flows", Lean.toJson (input.flowsTo output))]).compress
