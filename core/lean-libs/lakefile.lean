import Lake
open Lake DSL

package Fabric {
  -- add package configuration options here
}

@[default_target]
lean_lib ActionDSL {
  roots := #[`ActionDSL, `ActionDSL.Safety, `ActionDSL.Extended, `ActionDSL.Windows]
}

/-- Runtime micro-interpreter + ActionDSL↔DFA coupling (F33 / P4). -/
lean_lib Runtime {
  roots := #[`Runtime.MicroInterp, `Runtime.Refinement, `Runtime.ResponseBound, `Runtime.WasiImports, `Runtime.ExtendedAdapter, `Runtime.Schedule,
    `Runtime.BoundedFIFO, `Runtime.GrantLedger, `Runtime.Signing, `Runtime.Release]
}

lean_lib Budget {
  roots := #[`Budget]
}

lean_lib Fabric {
  roots := #[`Fabric]
}

lean_lib SampleSpec

lean_lib RolePolicy where
  roots := #[`RolePolicy.Types]

lean_lib Capability {
  -- add library configuration options here
}

lean_lib Redaction {
  -- add library configuration options here
}

lean_lib Privacy {
  -- add library configuration options here
}

lean_lib Sandbox {
  -- add library configuration options here
}

lean_lib GenTrace {
  -- add library configuration options here
}

lean_lib Invariants {
  roots := #[`Invariants]
}

lean_lib Plan
lean_lib ProofBench
lean_lib ART
lean_lib Delta where
  roots := #[`Delta.Typing]

-- ExportDFA executable
lean_exe ExportDFA {
  root := `ExportDFA
}

-- Use vendored mathlib instead of fetching from git
require mathlib from "../../vendor/mathlib"
