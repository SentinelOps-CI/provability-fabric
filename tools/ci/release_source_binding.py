# SPDX-License-Identifier: Apache-2.0
"""Read-only release source binding against GitHub's Git-object API.

The operator independently pins the repository, tag object, commit, tree and
workflow digests. Provider metadata is trusted; this is not a local Git
object database or a guarantee of tag protection or execution.
"""
from dataclasses import dataclass
import base64
import binascii
import hashlib
from http.client import HTTPException
import json
import re
from urllib.error import URLError
from urllib.request import Request, build_opener

from tools.ci.github_run_evidence import EvidenceError, NoRedirect, MAX_BYTES, _check, _json_object

GIT = re.compile(r"[0-9a-f]{40}\Z")
SHA = re.compile(r"[0-9a-f]{64}\Z")
REPO = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")
TAG = re.compile(r"v[A-Za-z0-9._-]{1,127}\Z")
WORKFLOW = re.compile(r"\.github/workflows/[A-Za-z0-9_.-]+\.ya?ml\Z")
MAX_WORKFLOW = 256 * 1024


@dataclass(frozen=True)
class SourcePolicy:
    repository: str
    repository_id: int
    release_tag: str
    tag_object: str
    commit: str
    tree: str
    workflow_path: str
    workflow_sha256: str

    def validate(self):
        _check(type(self.repository) is str and REPO.fullmatch(self.repository)
               and all(part not in (".","..") for part in self.repository.split("/"))
               and type(self.repository_id) is int and self.repository_id > 0
               and type(self.release_tag) is str and TAG.fullmatch(self.release_tag)
               and not self.release_tag.endswith(".") and ".." not in self.release_tag
               and not self.release_tag.endswith(".lock")
               and all(type(x) is str and GIT.fullmatch(x) for x in (self.tag_object,self.commit,self.tree))
               and type(self.workflow_path) is str and WORKFLOW.fullmatch(self.workflow_path)
               and type(self.workflow_sha256) is str and SHA.fullmatch(self.workflow_sha256),
               "invalid independent source policy")


def _object(value, kind, sha):
    _check(type(value) is dict and value.get("type")==kind and value.get("sha")==sha,
           "Git object identity mismatch")


def verify(policy, read):
    """Resolve an exact lightweight or single-level annotated tag and blob.

    read is an internal fixed-endpoint reader, injectable for offline tests.
    """
    _check(type(policy) is SourcePolicy, "invalid source policy")
    policy.validate()
    repo = read("")
    _check(type(repo) is dict and type(repo.get("id")) is int and repo["id"]==policy.repository_id
           and repo.get("full_name")==policy.repository, "repository identity mismatch")
    tag_path = "/git/ref/tags/"+policy.release_tag
    def tag_ref():
        ref=read(tag_path)
        _check(type(ref) is dict and ref.get("ref")=="refs/tags/"+policy.release_tag
               and type(ref.get("object")) is dict, "tag reference mismatch")
        obj=ref["object"]
        _check(obj.get("sha")==policy.tag_object and obj.get("type") in ("commit","tag"),
               "tag object mismatch")
        return obj["type"],obj["sha"]
    kind,oid=tag_ref()
    if kind=="tag":
        tag=read("/git/tags/"+oid)
        _check(type(tag) is dict and tag.get("sha")==oid and tag.get("tag")==policy.release_tag,
               "annotated tag identity mismatch")
        _object(tag.get("object"),"commit",policy.commit)
    else:
        _check(oid==policy.commit,"lightweight tag target mismatch")
    commit=read("/git/commits/"+policy.commit)
    _check(type(commit) is dict and commit.get("sha")==policy.commit
           and type(commit.get("tree")) is dict and commit["tree"].get("sha")==policy.tree,
           "commit/tree mismatch")
    tree=policy.tree
    parts=policy.workflow_path.split("/")
    for i,part in enumerate(parts):
        obj=read("/git/trees/"+tree)
        _check(type(obj) is dict and obj.get("sha")==tree and obj.get("truncated") is False
               and type(obj.get("tree")) is list
               and all(type(entry) is dict for entry in obj["tree"]), "invalid or truncated Git tree")
        matches=[entry for entry in obj["tree"] if entry.get("path")==part]
        _check(len(matches)==1,"workflow path missing or ambiguous")
        entry=matches[0]
        expected_type,expected_mode=("blob","100644") if i==len(parts)-1 else ("tree","040000")
        _check(entry.get("type")==expected_type and entry.get("mode")==expected_mode
               and type(entry.get("sha")) is str and GIT.fullmatch(entry["sha"]),
               "workflow path is not ordinary pinned Git content")
        tree=entry["sha"]
    blob=read("/git/blobs/"+tree)
    _check(type(blob) is dict and blob.get("sha")==tree and blob.get("encoding")=="base64"
           and type(blob.get("content")) is str and type(blob.get("size")) is int
           and 0 < blob["size"] <= MAX_WORKFLOW,"invalid workflow blob")
    try:
        # GitHub wraps base64 lines; no arbitrary whitespace or other alphabet.
        data=base64.b64decode(blob["content"].replace("\n",""),validate=True)
    except (ValueError,binascii.Error):
        raise EvidenceError("invalid workflow base64") from None
    _check(len(data)==blob["size"] and len(data)<=MAX_WORKFLOW,"workflow size mismatch")
    git_id=hashlib.sha1(b"blob "+str(len(data)).encode("ascii")+b"\0"+data,
                        usedforsecurity=False).hexdigest()
    _check(git_id==tree and hashlib.sha256(data).hexdigest()==policy.workflow_sha256,
           "workflow content digest mismatch")
    _check(tag_ref()==(kind,oid),"tag changed during source verification")
    return {"repository_id":policy.repository_id,"release_tag":policy.release_tag,
            "tag_object":oid,"commit":policy.commit,"tree":policy.tree,
            "workflow_blob":tree,"workflow_sha256":policy.workflow_sha256}


def retrieve(policy, token):
    """Verify source objects through fixed authenticated API paths, no redirects."""
    _check(type(policy) is SourcePolicy,"invalid source policy")
    policy.validate()
    _check(type(token) is str and bool(token) and not any(c.isspace() for c in token),
           "missing API credential")
    opener=build_opener(NoRedirect())
    root="https://api.github.com/repos/"+policy.repository
    def read(path):
        try:
            request=Request(root+path,headers={"Authorization":"Bearer "+token,
                "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
                "User-Agent":"pf-release-source-verifier"})
            with opener.open(request,timeout=20) as response:
                _check(response.status==200,"unexpected Git API status")
                data=response.read(MAX_BYTES+1)
            _check(len(data)<=MAX_BYTES,"Git API response exceeds limit")
            obj=json.loads(data,object_pairs_hook=_json_object)
            _check(type(obj) is dict,"invalid Git API response")
            return obj
        except EvidenceError:
            raise
        except (URLError,OSError,HTTPException,ValueError,RecursionError):
            raise EvidenceError("Git source retrieval failed") from None
    return verify(policy,read)
