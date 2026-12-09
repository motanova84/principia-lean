"""QCAL II.095–132 numerical regression lab; not a proof of RH."""
import json, math, cmath, platform
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.special import digamma
from scipy.optimize import brentq
import mpmath as mp
from pathlib import Path

def run():
    tests={}
    def check(name,error,tol=1e-9,**extra):
        tests[name]={'error':float(error),'tolerance':tol,'pass':bool(error<=tol),**extra}
    phi=(1+math.sqrt(5))/2
    for v in [-3,0,2]:
        g=np.diag([math.exp(-v),1,phi**2*math.exp(-v)])
        check(f'metric_{v}',abs(np.linalg.det(g)/(phi**2*math.exp(-2*v))-1))
    check('log_phase',abs(cmath.exp(3j*math.log(35))-cmath.exp(3j*math.log(5))*cmath.exp(3j*math.log(7))))
    z=cmath.exp(-(.5+3j)*math.log(2)); R=1/(1-z)
    check('euler_neumann',abs(sum(z**r for r in range(120))-R))
    check('euler_log_derivative',abs(sum(math.log(2)*z**r for r in range(1,120))-math.log(2)*z/(1-z)))
    C=float(digamma(.25)-math.log(math.pi))
    J=lambda v: math.exp(-v/2)/(-math.expm1(-2*v))
    for t in [0,1,7,30]:
        q=quad(lambda v:4*J(v)*math.sin(t*v/2)**2,0,100,epsabs=1e-10,limit=1000)[0]
        check(f'digamma_{t}',abs(q-(digamma(.25+.5j*t).real-digamma(.25))),1e-8)
    # normalized a(v)=pi^-1/4 exp(-v²/2), K(v)=exp(-v²/4).
    D=quad(lambda v:2*J(v)*(-math.expm1(-v*v/4)),0,100,epsabs=1e-11)[0]
    arch=quad(lambda t: math.exp(-t*t)/math.sqrt(math.pi)*(digamma(.25+.5j*t).real-math.log(math.pi)),-12,12,epsabs=1e-10)[0]
    check('archimedean_plancherel',abs(C+D-arch),1e-9)
    def prime_sum(N):
        sieve=bytearray(b'\x01')*(N+1); sieve[:2]=b'\x00\x00'
        for p in range(2,math.isqrt(N)+1):
            if sieve[p]: sieve[p*p::p]=b'\x00'*(((N-p*p)//p)+1)
        terms=[]
        for p in range(2,N+1):
            if sieve[p]:
                n=p; lp=math.log(p)
                while n<=N:
                    v=math.log(n); terms.append(2*lp/math.sqrt(n)*math.exp(-v*v/4)); n*=p
        return math.fsum(terms)
    P=prime_sum(100000); P0=prime_sum(10000)
    polar=4*math.sqrt(math.pi)*math.exp(.25)
    check('gaussian_prime_cutoff',abs(P-P0),1e-4)
    mp.mp.dps=35
    f=lambda g: float(mp.re(mp.besselk(2j*g,2)))
    grid=np.linspace(.1,10,200); roots=[]
    for a,b in zip(grid[:-1],grid[1:]):
        if f(a)*f(b)<0:
            root=brentq(f,a,b,xtol=1e-13); roots.append(root)
            if len(roots)==3: break
    assert len(roots)==3
    for i,r in enumerate(roots):
        check(f'bessel_dirichlet_{i}',abs(f(r)),1e-12,gamma=r)
    T=20.; A=1.; b=1.; vt=math.log(T*T/A)
    integ=quad(lambda v:math.sqrt(max(0,T*T-A*math.exp(v))),0,vt)[0]
    exact=2*T*(math.acosh(T/b)-math.sqrt(1-b*b/(T*T)))
    check('radial_action',abs(integ-exact),1e-8)
    return {'versions':{'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'mpmath':mp.__version__},'tests':tests,'passed':sum(t['pass'] for t in tests.values()),'total':len(tests),'gaussian_weil':{'polar':polar,'diagonal':C,'continuous':D,'prime_cutoff_100000':P,'Q_truncated':polar+C+D-P,'cutoff_difference':P-P0,'warning':'single Gaussian, finite prime cutoff, numerical not certification or RH proof'}}
if __name__=='__main__':
    r=run(); Path(__file__).with_name('resultados.json').write_text(json.dumps(r,indent=2)+'\n'); print(json.dumps(r,indent=2)); assert r['passed']==r['total']
