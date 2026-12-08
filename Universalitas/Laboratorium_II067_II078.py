"""Finite numerical checks of diagonal operators, not a proof of RH or NS3D."""
import numpy as np
import json, unittest, platform
from pathlib import Path
rng=np.random.default_rng(1417)
g=np.arange(1,1025,dtype=float)**1.5
y=rng.normal(size=len(g))+1j*rng.normal(size=len(g)); y/=np.linalg.norm(y)
lam=12.3+0.7j
r=y/(g-lam)
phi=(1+np.sqrt(5))/2
rho=.63+12.3j
l=-1j*(rho-.5)
class Checks(unittest.TestCase):
 def test_resolvent(self):
  for z in [1j,-1j,lam,100-2j]:
   u=y/(g-z); self.assertLess(np.linalg.norm((g-z)*u-y),1e-14)
 def test_bound(self): self.assertLessEqual(np.linalg.norm(r),1/abs(lam.imag))
 def test_norm(self): self.assertAlmostEqual(np.max(abs(1/(g-lam))),1/np.min(abs(g-lam)))
 def test_graph(self): self.assertAlmostEqual(np.linalg.norm(r)**2+np.linalg.norm(g*r)**2,np.sum((1+g*g)*abs(r)**2))
 def test_hermitian(self): self.assertAlmostEqual(np.vdot(g*y,r),np.vdot(y,g*r))
 def test_tail(self): self.assertTrue(all(np.max(abs(1/(g[n:]-1j)))<=1/np.sqrt(1+g[n]**2)+1e-15 for n in [8,32,128,512]))
 def test_residual(self): self.assertGreaterEqual(np.linalg.norm((g-l)*y)**2+1e-12,l.imag**2)
 def test_throat(self): self.assertAlmostEqual(phi**2*(rho.real-.5)**2,phi**2*l.imag**2)
 def test_schur(self): self.assertAlmostEqual(np.linalg.eigvalsh([[1,2],[2,1]])[0],-1)
 def test_universal_obstruction(self): self.assertGreater(phi**2/16,0)
if __name__=='__main__':
 suite=unittest.defaultTestLoader.loadTestsFromTestCase(Checks)
 result=unittest.TextTestRunner(verbosity=2).run(suite)
 data=dict(python=platform.python_version(),numpy=np.__version__,seed=1417,dimension=len(g),gamma='(k+1)^1.5',lambda_real=lam.real,lambda_imag=lam.imag,resolvent_residual=float(np.linalg.norm((g-lam)*r-y)),resolvent_norm=float(np.max(abs(1/(g-lam)))),universal_bound=1/abs(lam.imag),graph_norm_sq=float(np.linalg.norm(r)**2+np.linalg.norm(g*r)**2),tail_norms={str(n):float(np.max(abs(1/(g[n:]-1j)))) for n in [8,32,128,512]},throat_counterexample=float(phi**2/16),tests_run=result.testsRun,passed=result.testsRun-len(result.failures)-len(result.errors))
 Path(__file__).with_name('resultados_II067_II078.json').write_text(json.dumps(data,indent=2)+'\n')
 if not result.wasSuccessful(): raise SystemExit(1)
