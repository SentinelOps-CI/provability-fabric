# SPDX-License-Identifier: Apache-2.0
import base64
import copy
from dataclasses import replace
import hashlib
import unittest
from unittest.mock import patch
from tools.ci.github_run_evidence import EvidenceError
from tools.ci.release_source_binding import SourcePolicy,verify,retrieve

class SourceTests(unittest.TestCase):
    def setUp(self):
        raw=b"name: CI\n"
        blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw,usedforsecurity=False).hexdigest()
        self.p=SourcePolicy("owner/repo",123,"v1.0.0","a"*40,"b"*40,"c"*40,
                            ".github/workflows/ci.yml",hashlib.sha256(raw).hexdigest())
        self.ref="/git/ref/tags/v1.0.0"
        self.blob="/git/blobs/"+blob
        self.objects={
            "":{"id":123,"full_name":"owner/repo"},
            self.ref:{"ref":"refs/tags/v1.0.0","object":{"type":"tag","sha":"a"*40}},
            "/git/tags/"+"a"*40:{"sha":"a"*40,"tag":"v1.0.0","object":{"type":"commit","sha":"b"*40}},
            "/git/commits/"+"b"*40:{"sha":"b"*40,"tree":{"sha":"c"*40}},
            "/git/trees/"+"c"*40:{"sha":"c"*40,"truncated":False,"tree":[{"path":".github","type":"tree","mode":"040000","sha":"d"*40}]},
            "/git/trees/"+"d"*40:{"sha":"d"*40,"truncated":False,"tree":[{"path":"workflows","type":"tree","mode":"040000","sha":"e"*40}]},
            "/git/trees/"+"e"*40:{"sha":"e"*40,"truncated":False,"tree":[{"path":"ci.yml","type":"blob","mode":"100644","sha":blob}]},
            self.blob:{"sha":blob,"encoding":"base64","size":len(raw),"content":base64.b64encode(raw).decode()},
        }

    def test_annotated_and_lightweight(self):
        self.assertEqual(verify(self.p,self.objects.__getitem__)["commit"],self.p.commit)
        self.objects[self.ref]["object"]={"type":"commit","sha":self.p.commit}
        self.assertEqual(verify(replace(self.p,tag_object=self.p.commit),self.objects.__getitem__)["tag_object"],self.p.commit)

    def test_substitution_and_ambiguity(self):
        mutations=(
            ("",lambda x:x.update(id=True)),
            (self.ref,lambda x:x["object"].update(sha="0"*40)),
            ("/git/tags/"+"a"*40,lambda x:x["object"].update(type="tag")),
            ("/git/commits/"+"b"*40,lambda x:x["tree"].update(sha="0"*40)),
            ("/git/trees/"+"c"*40,lambda x:x.update(truncated=True)),
            ("/git/trees/"+"e"*40,lambda x:x["tree"][0].update(mode="120000")),
            ("/git/trees/"+"e"*40,lambda x:x["tree"].append(copy.deepcopy(x["tree"][0]))),
            (self.blob,lambda x:x.update(content=base64.b64encode(b"name: XX\n").decode())),
        )
        for path,change in mutations:
            with self.subTest(path=path,change=change):
                objects=copy.deepcopy(self.objects);change(objects[path])
                with self.assertRaises(EvidenceError): verify(self.p,objects.__getitem__)

    def test_moved_tag_during_read(self):
        seen=0
        def read(path):
            nonlocal seen
            if path==self.ref:
                seen+=1
                if seen==2:
                    return {"ref":"refs/tags/v1.0.0","object":{"type":"tag","sha":"0"*40}}
            return self.objects[path]
        with self.assertRaises(EvidenceError): verify(self.p,read)

    def test_invalid_policy_before_transport(self):
        with patch("tools.ci.release_source_binding.build_opener") as opener:
            with self.assertRaises(EvidenceError): retrieve(replace(self.p,release_tag="v../bad"),"fixture")
            opener.assert_not_called()

if __name__=="__main__":
    unittest.main()
