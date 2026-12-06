import copy
import subprocess
import tempfile
import unittest
from pathlib import Path
from pgcr_certificate import collect_evidence, merkle, sha
from pgcr_verify import verify, independent_merkle

class TestCertificate(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)
        self.git("init","-q")
        self.git("config","user.email","test@example.invalid")
        self.git("config","user.name","PGCR test")
        (self.root/"Alpha.lean").write_text("namespace Test\ntheorem id_ok (x : Nat) : x = x := rfl\nend Test\n")
        self.git("add",".")
        self.git("commit","-qm","fixture")
    def git(self,*args):
        return subprocess.check_output(["git","-C",str(self.root),*args],text=True)
    def test_determinism(self):
        a=collect_evidence(self.root)
        self.assertEqual(a,collect_evidence(self.root))
        self.assertEqual(a["certification_status"],"PENDING")
        self.assertEqual(verify(self.root,a),2)
    def test_content_root_rename(self):
        a=collect_evidence(self.root)
        self.git("mv","Alpha.lean","Beta.lean")
        self.git("commit","-qm","rename")
        b=collect_evidence(self.root)
        self.assertEqual(a["evidence"]["source_merkle_sha256"],b["evidence"]["source_merkle_sha256"])
        self.assertNotEqual(a["evidence"]["path_manifest_sha256"],b["evidence"]["path_manifest_sha256"])
        with self.assertRaises(ValueError): verify(self.root,a)
    def test_tampering(self):
        a=collect_evidence(self.root)
        for key in ("measurement","picode_discriminant","evidence","geometry"):
            b=copy.deepcopy(a)
            b[key]["injected"]=True
            with self.assertRaises(ValueError): verify(self.root,b)
    def test_no_unearned_certification(self):
        a=collect_evidence(self.root)
        a["certification_status"]="CERTIFIED"
        with self.assertRaises(ValueError): verify(self.root,a)
    def test_dirty_source(self):
        a=collect_evidence(self.root)
        (self.root/"Alpha.lean").write_text("theorem bad : False := sorry\n")
        with self.assertRaises(ValueError): verify(self.root,a)
        with self.assertRaises(ValueError): collect_evidence(self.root)
    def test_merkle_multiplicity(self):
        a,b,c=[sha(x) for x in (b"a",b"b",b"c")]
        for leaves in ([],[a],[a,b],[a,b,c],[a,b,c,c]):
            self.assertEqual(merkle(leaves),independent_merkle(leaves))
            self.assertEqual(merkle(leaves),merkle(leaves[::-1]))
        self.assertNotEqual(merkle([a,b,c]),merkle([a,b,c,c]))

if __name__=="__main__":
    unittest.main()
