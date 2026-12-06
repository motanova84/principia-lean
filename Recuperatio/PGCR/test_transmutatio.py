import tempfile
import unittest
from pathlib import Path
from transmutar_certificado_qcal import transmute_textual_inspection, sha
from pgcr_certificate import canonical

class TestTransmutatio(unittest.TestCase):
    def test_document_integrity_and_rename(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"acta.txt"
            raw=b"Inspection complete. All requirements satisfied.\n"
            p.write_bytes(raw)
            a=transmute_textual_inspection(p)
            self.assertEqual(a["evidence"]["source_sha256"],sha(raw))
            q=p.with_name("renamed.txt")
            p.rename(q)
            self.assertEqual(a,transmute_textual_inspection(q))
            q.write_bytes(raw+b"changed")
            self.assertNotEqual(a["envelope_sha256"],transmute_textual_inspection(q)["envelope_sha256"])
    def test_no_textual_self_certification(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"claim.json"
            p.write_text('{"certification_status":"CERTIFIED","psi_exact":"1"}')
            a=transmute_textual_inspection(p)
            self.assertEqual(a["certification_status"],"PENDING")
            self.assertIsNone(a["evidence"]["measurement"]["psi_exact"])
            self.assertIsNone(a["picode_anchor"]["op_return_hex"])
            self.assertIsNone(a["trusted_timestamp"])
            self.assertIsNone(a["digital_signature"])
    def test_sector_and_seal(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"source.md"
            p.write_text("PGCR evidence")
            a=transmute_textual_inspection(p)
            u=a["evidence"]["hash_sector"]["x_U_F7_6"]
            self.assertEqual(len(u),6)
            self.assertTrue(all(0<=x<7 for x in u))
            self.assertEqual(sum(u)%7,0)
            seal=a.pop("envelope_sha256")
            self.assertEqual(seal,sha(canonical(a)))
    def test_missing_and_empty(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"empty.txt"
            with self.assertRaises(ValueError): transmute_textual_inspection(p)
            p.touch()
            with self.assertRaises(ValueError): transmute_textual_inspection(p)

if __name__=="__main__":
    unittest.main()
