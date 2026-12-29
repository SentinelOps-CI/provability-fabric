/-
SPDX-License-Identifier: Apache-2.0
Emit one JSON line per configuration for the Rust conformance test.
-/
import Lean.Data.Json
import Runtime.WasiImports

open PF.Runtime.WasiImports

def main : IO Unit := do
  for network in [false, true] do
    for fs in [false, true] do
      IO.println (Lean.Json.mkObj [
        ("network", Lean.toJson network), ("fs", Lean.toJson fs),
        ("blocked", Lean.toJson (blocked network fs))]).compress
