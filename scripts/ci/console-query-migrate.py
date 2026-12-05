# SPDX-License-Identifier: Apache-2.0
"""Apply only the React Query v5 API-shape migration in a disposable console."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
def replace(path, old, new, count=1):
    file = root / path
    content = file.read_text()
    if content.count(old) != count:
        raise ValueError(f"{path}: expected {count} occurrences of {old!r}")
    file.write_text(content.replace(old, new))

for path in ("src/App.tsx", "src/pages/PerfPage.tsx", "src/pages/PoliciesPage.tsx"):
    replace(path, "from 'react-query'", "from '@tanstack/react-query'")
replace("src/pages/PerfPage.tsx",
        "useQuery<SLOResponse>('runtime-slo', getRuntimeSLO)",
        "useQuery<SLOResponse>({ queryKey: ['runtime-slo'], queryFn: getRuntimeSLO })")
for function in ("compilePolicy", "buildPolicy", "runProofs", "deployPolicy"):
    replace("src/pages/PoliciesPage.tsx", f"useMutation({function}, {{",
            f"useMutation({{ mutationFn: {function},")
replace("src/pages/PoliciesPage.tsx", ".isLoading", ".isPending", count=4)
