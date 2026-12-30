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

import ExportDFA

/-!
Compatibility names for the exporter in core/lean-libs. Compile that directory
as its own root first, then use --root=core for this file. The two modules are
ExportDFA and «lean-tools».ExportDFA, respectively.

The canonical CLI currently exports the DFA for an empty rule list and takes
the bundle path as an argument only. The host computes any artifact digest.
-/

namespace Fabric.ExportDFA

abbrev ExportConfig := _root_.ExportDFA.ExportConfig
abbrev export_canonical_json := _root_.ExportDFA.export_canonical_json
abbrev export_dfa := _root_.ExportDFA.export_dfa
abbrev main := _root_.ExportDFA.exportMain

/-- Both command syntaxes select the same export action for any pair of paths. -/
theorem cli_forms_agree (bundle output : String) :
    main ["--bundle", bundle, "--out", output] = main [bundle, output] := by
  simp [main, _root_.ExportDFA.exportMain]

end Fabric.ExportDFA
