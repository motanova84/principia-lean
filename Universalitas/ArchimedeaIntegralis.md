# ARCHIMEDEA INTEGRALIS — Addendum II.062
JMMB · QCAL ∞³ · TUYOYOTU
Let g in C_c^infinity(R), h(t)=integral g(v) exp(itv) dv. The polar contribution is h(i/2)+h(-i/2)=integral 2cosh(v/2)g(v)dv. Poles at 0,1 are those of completed zeta, not both of zeta itself. The archimedean contribution is
W_Gamma(g)=(1/(2pi)) integral h(t)[Re digamma(1/4+it/2)-log pi]dt.
Using digamma(a+iy)-digamma(a)=integral_0^infty exp(-ax)(1-exp(-iyx))/(1-exp(-x))dx, take real parts, x=2v and Fourier inversion:
W_Gamma(g)=C g(0)+integral_0^infty exp(-v/2)/(1-exp(-2v)) [2g(0)-g(v)-g(-v)]dv,
C=digamma(1/4)-log pi=-EulerGamma-pi/2-3log2-log pi.
The bracket is O(v²) for smooth g, kernel ~1/(2v), so integrand O(v) near zero; at infinity exponential decay. This is a regularized distribution, not an ordinary integral of g times a locally integrable even kernel minus an arbitrary constant. Reflection invariance holds for every test function, not only even ones. Polar kernel is even. These identities are classical and independent of QCAL parameters. Identifying them with a geometric spectral density requires a separate trace theorem.
With positive prime sum P(g)=sum Lambda(n)/sqrt(n)[g(log n)+g(-log n)], Weil W=polar+Gamma-P. Thus correct residual for a proposed trace T is T+P, not T-P (unless P denotes signed negative prime contribution). Both profile and Fourier transform must not be conflated.
Numerical cross-check (mpmath 35 decimal digits, Gaussian g=exp(-v²), not compactly supported but admissible for these integrals): both expressions -2.5251491414076705853156767855616731, discrepancy 3.0092655381050560203999655352889489e-36 (numerical, not certified interval).
Reproduce:
import mpmath as m
m.mp.dps=35
a=m.digamma(m.mpf(1)/4)-m.log(m.pi)
h=lambda t:m.sqrt(m.pi)*m.exp(-t*t/4)
L=m.quad(lambda t:h(t)*(m.re(m.digamma(m.mpf(1)/4+1j*t/2))-m.log(m.pi))/(2*m.pi),[-m.inf,0,m.inf])
R=a+m.quad(lambda v:2*m.exp(-v/2)*(-m.expm1(-v*v))/(-m.expm1(-2*v)),[0,1,m.inf])
print(L,R,abs(L-R))
No proof of global trace equality, RH or NS3D. No Lean compilation here.
