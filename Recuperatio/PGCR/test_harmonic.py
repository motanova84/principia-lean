from fractions import Fraction as Q
import math
import unittest
from pgcr_harmonic import (F0_HZ, RELATIVE_PERIOD, ABSOLUTE_PERIOD,
    build_zero_trace_profile, compute_modal_frequencies, evaluate_toroidal_dynamics)

class TestHarmonicDynamics(unittest.TestCase):
    def test_trace_and_frequencies(self):
        self.assertEqual(sum(build_zero_trace_profile()),0)
        f=compute_modal_frequencies()
        self.assertEqual(len(f),15)
        self.assertEqual(f[0],F0_HZ*Q(134,105))
        self.assertEqual(f[1:], [F0_HZ*Q(1441,1470)]*14)
        self.assertEqual(sum(f),15*F0_HZ)
    def test_evolution(self):
        t=Q(7,20)
        r=evaluate_toroidal_dynamics(t)
        f=compute_modal_frequencies()
        self.assertEqual(r["phases_turns_15_rat"],[str((x*t)%1) for x in f])
        self.assertEqual(r["relative_turns_15_rat"],[str(((x-F0_HZ)*t)%1) for x in f])
        expected=(math.cos(math.pi*float((f[0]-F0_HZ)*t))**2+
                  14*math.cos(math.pi*float((f[1]-F0_HZ)*t))**2)/15
        self.assertAlmostEqual(r["psi_orient_t"]["numerical_eval_approx"],expected,places=7)
    def test_initial_alignment(self):
        r=evaluate_toroidal_dynamics(Q(0))
        self.assertEqual(r["phases_turns_15_rat"],["0"]*15)
        self.assertEqual(r["psi_orient_t"]["decimal_6"],"1.000000")
    def test_recurrence(self):
        f=compute_modal_frequencies()
        self.assertEqual([(x-F0_HZ)*RELATIVE_PERIOD for x in f],[14]+[-1]*14)
        self.assertEqual(evaluate_toroidal_dynamics(RELATIVE_PERIOD)["relative_turns_15_rat"],["0"]*15)
        self.assertEqual(evaluate_toroidal_dynamics(ABSOLUTE_PERIOD)["phases_turns_15_rat"],["0"]*15)
    def test_seal_separation(self):
        h="a"*64
        a=evaluate_toroidal_dynamics(0,permanent_merkle_sha256=h)
        b=evaluate_toroidal_dynamics(Q(7,20),permanent_merkle_sha256=h)
        self.assertEqual(a["seals"]["permanent_document_merkle_sha256"],b["seals"]["permanent_document_merkle_sha256"])
        self.assertNotEqual(a["seals"]["dynamic_phase_sha256"],b["seals"]["dynamic_phase_sha256"])
        self.assertEqual(a,evaluate_toroidal_dynamics(0,permanent_merkle_sha256=h))
    def test_defect_and_input_validation(self):
        r=evaluate_toroidal_dynamics(0,[Q(7,2)]+[0]*14)
        self.assertEqual(r["relative_turns_15_rat"],["1/2"]+["0"]*14)
        self.assertAlmostEqual(r["psi_orient_t"]["numerical_eval_approx"],14/15,places=7)
        for t in (0.1,True):
            with self.assertRaises(ValueError): evaluate_toroidal_dynamics(t)
        with self.assertRaises(ValueError): evaluate_toroidal_dynamics(0,[0]*14)

if __name__=="__main__":
    unittest.main()
