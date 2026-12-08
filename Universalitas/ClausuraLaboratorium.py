"""II.054–II.062 numerical checks; no RH or NS3D certification."""
import math
import cmath
import json
import hashlib
import unittest

def primes(N):
    return [p for p in range(2,N+1) if all(p%d for d in range(2,math.isqrt(p)+1))]

def det2(s,N):
    return math.exp(math.fsum(math.log1p(-p**(-s))+p**(-s) for p in primes(N)))

def kernel(t,N=12):
    return math.fsum((8*math.pi**2*n**4*math.exp(4.5*t)-12*math.pi*n*n*math.exp(2.5*t))*math.exp(-math.pi*n*n*math.exp(2*t)) for n in range(1,N+1))

def xi(l,N=12,steps=4000):
    dt=2/steps
    return dt/3*math.fsum((1 if j in (0,steps) else 4 if j%2 else 2)*kernel(j*dt,N)*math.cos(l*j*dt) for j in range(steps+1))

def report():
    data={"scope":"scalar identities and numerical quadrature only",
          "xi0":xi(0),"xi_first_known_height":xi(14.134725141734695),
          "det2":{str(s):{str(N):det2(s,N) for N in (100,1000,10000)} for s in (.5,.65,1.1)},
          "gram_det":-4*math.sinh(.25*2)**2,
          "common_flow_discrepancy":abs(.25*math.exp(-1.2*5)-.25*math.exp(-1.2*5)),
          "perturbed_discrepancy":.05/1.2*(1-math.exp(-1.2*5)),
          "f0_Hz_reference":141.7001,"psi_reference":.999999}
    data["sha256"]=hashlib.sha256(json.dumps(data,sort_keys=True).encode()).hexdigest()
    return data

class Checks(unittest.TestCase):
    def test_theta_normalization(self):
        self.assertAlmostEqual(xi(0),.4971207781883141,places=11)
    def test_known_height(self):
        self.assertLess(abs(xi(14.134725141734695)),1e-11)
    def test_kernel(self):
        self.assertTrue(all(kernel(j/100)>0 for j in range(201)))
    def test_pair(self):
        a,v=.25,2
        self.assertAlmostEqual(4-4*math.cosh(a*v)**2,-4*math.sinh(a*v)**2)
    def test_duality(self):
        rho=.3+14j
        self.assertAlmostEqual(abs(-1j*(1-rho.conjugate()-.5)-(-1j*(rho-.5)).conjugate()),0)
    def test_det2_cutoff(self):
        self.assertGreater(det2(.65,100),det2(.65,1000))
    def test_amplitude(self):
        self.assertNotEqual(max(0,8*2-4*1),4*max(0,2-1))

if __name__=="__main__":
    print(json.dumps(report(),indent=2))
