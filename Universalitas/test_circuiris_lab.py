import math
import unittest
from circuiris_lab import (F0, PSI, PHI, parameters, gaussian_mass, orbital_weight,
    nonlinear_coefficient, threshold, oscillator, energy, viscous_scales,
    arithmetic_defect, hydro_defect)


class CircuirisTests(unittest.TestCase):
    def test_exact_inputs(self):
        self.assertEqual(F0.numerator, 1417001)
        self.assertEqual(F0.denominator, 10000)
        self.assertEqual(PSI.numerator, 999999)

    def test_golden_duality(self):
        p = parameters()
        self.assertTrue(math.isclose(p["upper_hz"]*p["lower_hz"], float(F0)**2))
        self.assertTrue(math.isclose(p["upper_hz"]-p["lower_hz"], float(F0)))

    def test_dimensional_identities(self):
        p = parameters()
        self.assertTrue(math.isclose(2*math.pi*p["radius_equivalent_m"], p["wavelength_m"]))
        self.assertTrue(math.isclose(p["omega_rad_s"]*p["period_s"], 2*math.pi))

    def test_gaussian_mass(self):
        for a in (.1, 1, PHI**2, 20):
            for r in (0, .1, 1, 10):
                inside, outside = gaussian_mass(a, r)
                self.assertGreaterEqual(inside, 0)
                self.assertGreaterEqual(outside, 0)
                self.assertAlmostEqual(inside+outside, 1)

    def test_orbital_restoration(self):
        for p in (2, 3, 5, 7, 101):
            for k in (1, 2, 5, 10):
                self.assertTrue(math.isclose(orbital_weight(p,k), math.log(p)/p**(k/2)))

    def test_threshold(self):
        A = nonlinear_coefficient(.7, 1.2)
        K = 2.
        self.assertTrue(math.isclose(A*threshold(.7,1.2,K)**2, K))

    def test_oscillator(self):
        z,v = oscillator(0, 2., 3.)
        self.assertAlmostEqual(z, 2)
        self.assertAlmostEqual(v, 3)
        samples = [energy(t) for t in (0, 1, 10, 100, 1000)]
        self.assertTrue(all(b <= a*(1+1e-12) for a,b in zip(samples,samples[1:])))

    def test_viscous_scales(self):
        for nu in (1e-9,1e-6,1e-3):
            a,b,eps = viscous_scales(nu)
            self.assertTrue(math.isclose(a,b))
            self.assertGreater(eps,0)

    def test_defects_and_obstruction(self):
        self.assertEqual(arithmetic_defect(.5),0)
        self.assertGreater(arithmetic_defect(.6),0)
        self.assertEqual(hydro_defect(1,2,1),0)
        self.assertGreater(hydro_defect(3**3,2,3**2),0)

    def test_invalid_inputs(self):
        for fn,args in ((gaussian_mass,(0,1)),(orbital_weight,(1,1)),
                        (threshold,(0,1,1)),(oscillator,(-1,)),
                        (viscous_scales,(0,))):
            with self.assertRaises(ValueError):
                fn(*args)


if __name__ == "__main__":
    unittest.main()
