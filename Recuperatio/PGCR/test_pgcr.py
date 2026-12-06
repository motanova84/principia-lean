"""Exact arithmetic regression tests, not empirical corpus measurements."""
import unittest
from fractions import Fraction as Q
from qcal_coherence_sensor import incidence, mv, tr, norm2, gram, hodge, discriminant, evaluate

class TestPGCR(unittest.TestCase):
    def test_incidence_laplacian(self):
        for n in (6,7):
            b=incidence(n)
            for i in range(n):
                for j in range(n):
                    self.assertEqual(sum(a*c for a,c in zip(b[i],b[j])), n*int(i==j)-1)

    def test_all_edge_basis_projections(self):
        b=incidence(7)
        for i in range(21):
            w=[Q(int(j==i)) for j in range(21)]
            c,g=hodge(w)
            self.assertEqual(mv(b,c),[0]*7)
            self.assertEqual(norm2(g),Q(2,7))
            self.assertEqual(norm2(c),Q(5,7))
            self.assertEqual(hodge(c),(c,[0]*21))
            self.assertEqual(hodge(g),([0]*21,g))

    def test_all_gram_columns_have_zero_residue(self):
        for col in tr(gram()):
            self.assertEqual(discriminant(list(map(Q,col))),[0]*6)

    def test_nonzero_residue(self):
        self.assertEqual(discriminant([Q(1)]+[Q(0)]*14),[1,6,0,0,0,0])

    def test_conditional_maximum(self):
        d={"edge_flow":[0]*21,"defect":[0]*15,
           "discriminant_coordinates":[0]*15,
           "total_declarations":["test.a"],"audited_declarations":["test.a"]}
        r=evaluate(d)
        self.assertEqual(r["psi_rational_conditional"],"1")
        self.assertIsNone(r["hodge_closure"])
        self.assertFalse(r["audit_evidence_independently_verified"])
        d["defect"][0]=1
        self.assertEqual(evaluate(d)["psi_rational_conditional"],"1/4")
        d["audited_declarations"]=[]
        self.assertEqual(evaluate(d)["psi_rational_conditional"],"0")

    def test_invalid_inventory(self):
        d={"edge_flow":[0]*21,"defect":[0]*15,
           "discriminant_coordinates":[0]*15,
           "total_declarations":["a"],"audited_declarations":["b"]}
        with self.assertRaises(ValueError):
            evaluate(d)

if __name__=="__main__":
    unittest.main()
