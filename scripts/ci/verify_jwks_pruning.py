# SPDX-License-Identifier: Apache-2.0
"""Reject unrelated lock changes in the unused JWT removal experiment."""
import json
import sys
import tomllib
from pathlib import Path

def packages(path):
    rows=tomllib.loads(Path(path).read_text())["package"]
    result={(p["name"],p["version"],p.get("source","")):p for p in rows}
    assert len(result)==len(rows)
    return result

before,after=map(packages,sys.argv[1:3])
assert set(after)<=set(before),"new or changed package identity"
key=("jwks-manager","0.1.0","")
assert key in before and key in after
expected=dict(before[key])
deps=expected["dependencies"]
assert deps.count("jsonwebtoken")==1
expected["dependencies"]=[dep for dep in deps if dep!="jsonwebtoken"]
assert after[key]==expected,"unexpected direct dependency changes"
for item,row in after.items():
    if item!=key:
        assert row==before[item], ("unrelated surviving package changed",item)
removed=set(before)-set(after)
assert any(row[0]=="jsonwebtoken" for row in removed)
assert not any(row[0]=="jsonwebtoken" for row in after)
metadata=json.loads(Path(sys.argv[3]).read_text())
assert not any(row["name"]=="jsonwebtoken" for row in metadata["packages"])
for row in sorted(removed):
    print("pruned",*row)
print("surviving locked identities",len(after))
