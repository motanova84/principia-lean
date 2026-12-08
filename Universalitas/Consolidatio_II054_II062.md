# PRINCIPIA GEOMETRIAE RELATIONIS
## LIBER II — UNIVERSALITAS · CLAUSURA RH–NS3D
### Consolidatio II.054–II.062
José Manuel Mota Burruezo · QCAL ∞³ · TUYOYOTU
Reference parameters: f0 = 141.7001 Hz; Psi = 0.999999. These are not premises of the classical arithmetic results.

Editorial synthesis, not a verbatim transcript. Preserve previous archive. No claim of unconditional RH, NS3D or equivalence.

## II.054 Factorizatio Weiliana
For phi in C_c^infinity(R), tilde(phi)(v)=conj(phi(-v)).
h(w)=integral conj(phi(r)) phi(r+w) dr; h(0)=||phi||², not |phi(0)|².
Use nonunitary Fourier transform Fg(t)=integral g(v) exp(itv) dv. Then Fh=|Fphi|². Plancherel includes 1/(2pi).
For positive polynomial-growth Radon measure mu, A_mu phi=Fphi in L²(mu), W_mu(h)=integral Fh dmu=||A_mu phi||². This is not identification with arithmetic Weil.
An absolutely continuous density cannot reproduce a nonzero atomic spectral measure even under RH.
Isolated symmetric pair kernel 2 exp(ibv) cosh(av) has two-point Gram determinant -4 sinh²(av); negative when av !=0. Does not isolate a pair from infinite spectrum.
Source: WeilPairPositivity.lean, commit a28e29d7a80bdbe0c9c2e94397c5d95231a3a9bb.

## II.055 Identitas Globalis
Mellin on dx/x is Fourier after v=log x. On dx the unitary map is exp(v/2)f(exp v). On metric g=dv²+exp(-v)(du²+Phi² dz²), volume Phi exp(-v), U=sqrt(Phi)exp(-v/2). Reflection transports to J_g psi(v)=exp(v)psi(-v); involutive unitary, not a metric isometry.
For a continuous linear distribution D, if D(tilde(phi)*phi)=0 for all complex test functions, complex polarization gives D(tilde(phi)*psi)=0. A smooth approximate identity gives D=0. Bochner–Schwartz applies only after positive type is established; cannot assume it for Weil.

## II.056 Ligatura Rigiditatis
G=Phi²(Re rho-1/2)², Delta=P-cD. Restricted ligature Delta=kG excludes strict dissipation. Prefer Delta+=max(0,Delta). Then Delta+=0 iff P<=cD. Equality of scalar images is conditional and not full-state uniqueness. Normalize Delta+/(Pstar+Delta+) with Pstar>0. Both normalized defect and 4(Re rho-1/2)² lie in [0,1) inside strip. Normalization does not derive equality.
Amplitude scaling u -> a u: P -> a³P, D -> a²D. For P>0, fixed linear coercivity fails for large a. The bounded arithmetic transverse defect cannot represent all unbounded signed excesses.

## II.057 Invariantia Ligaturae
L=R-N; L(t)=L(0)+integral(R'-N'). Common scalar semigroup S_t d=exp(-gamma t)d. Independent intertwining F U_t=S_t F preserves initial equality, not establishes it.
If R'=-gamma R+eta_R, N'=-gamma N+eta_N, |eta_R-eta_N|<=eps, then |L(t)|<=exp(-gamma t)|L(0)|+eps/gamma*(1-exp(-gamma t)).
Continuous paths of zeros of fixed nonzero entire xi are constant (discrete zero set). Strict contraction compatible with every actual zero would imply RH; compatibility is unproved.
If E'<=Delta and Delta+ integrable until finite maximal strong existence time, enstrophy stays bounded. Standard continuation on R³ or T³ under appropriate assumptions then applies. This is not an a priori universal estimate.

## II.058 Operator Communis
On T² x R with periods 2pi, J_g as above, P±=(I±J_g)/2. Normalized odd state eta=e^(v/2)/(2pi sqrt(Phi))*sqrt(2)/pi^(1/4)*v exp(-v²/2). Direct integration gives unit norm.
E_spec(rho)=Phi(Re rho-1/2) eta. E_NS(u)=sqrt(Delta+/Pstar) eta (nonlinear). Reflection-invariant residual Q=(Phi|Re rho-1/2|-sqrt(Delta+/Pstar))². Its vanishing is not proved.
No linear B on original velocity space can represent Delta+ by ||Bu||² for every amplitude if P>0. Tensor lifting is a research direction, not a closure of hierarchy.
E(T)<=E(0)+Pstar integral ||E_NS||².

## II.059 Plumbum Spectrale
Jxi rho=1-conj(rho) preserves height and reverses transverse deviation. Fixed iff Re rho=1/2, no condition on Im rho.
lambda=-i(rho-1/2); Im lambda=-(Re rho-1/2). Symmetry of an operator implies real eigenvalue for a nonzero domain eigenvector. The missing realization is H psi_rho=lambda(rho) psi_rho for all zeros of fixed Riemann xi.
Universal collapse on arbitrary rho and zero states contradicts Phi!=0. A universal correspondence over arbitrary xi contradicts xi=0, rho=1/4. Existence of associated dissipative states does not cover all NS initial data.
H_g=-i(partial_v-1/2) is unitarily equivalent to free momentum on R and has continuous spectrum. With hbar>0, real scalar locally integrable potential V is removable via phase integral V/hbar, with transported domains; no discrete confinement.
For invertible selfadjoint H with HS inverse, det2(I-lambda H^-1) has real zeros. Identification with Xi times entire nonvanishing factor remains open.

## II.060 Determinans Adelicum
On ell²(primes), L e_p=log(p)e_p, maximal diagonal domain, selfadjoint. K_s=exp(-sL). For Re s>1, det(I-K_s)=1/zeta(s); -zeta'/zeta=sum Lambda(n)n^-s. For q>=1, K_s in Schatten q iff q Re s>1 (prime reciprocal divergence).
det2(I-K_s)=prod_p (1-p^-s)exp(p^-s) for Re s>1/2; log det2=-sum_{k>=2} P(ks)/k. On real s=1/2+eps, det2~C sqrt(2eps), C>0. Thus not xi times entire nonvanishing factor. Boundary of summability is not localization of zeros.
Gaussian Mellin gives pi^-s/2 Gamma(s/2)/2. Completed xi=s(s-1)pi^-s/2 Gamma(s/2)zeta(s)/2; determinantal identity in Re s>1 only. Theta modularity by Poisson gives even normalized profile.

## II.061 Theta Primordialis
psi(x)=sum_{n>=1} exp(-pi n²x).
xi(s)=1/2+s(s-1)/2 integral_1^infty psi(x)[x^(s/2)+x^((1-s)/2)] dx/x.
Xi(lambda)=xi(1/2+i lambda)=integral_0^infty K(t)cos(lambda t)dt,
K=sum_{n>=1}(8pi²n⁴ exp(9t/2)-12pi n² exp(5t/2))exp(-pi n² exp(2t)).
K>0 for t>=0, smooth even extension, superexponential decay.
M_2m=integral t^(2m)K(t)dt. Hankel matrix M_{2(i+j)} strictly positive by polynomial Gram identity. This is not Weil positivity.
F(w)=Xi(i sqrt w)=sum gamma_m w^m/m!, gamma_m=m! M_2m/(2m)!.
Jensen polynomial J^{d,n}=sum binom(d,j)gamma_{n+j}X^j. RH equivalent to all Jensen polynomials hyperbolic by classical Laguerre–Polya theory. Degree-two condition M_{2n+2}² >= (2n+1)/(2n+3) M_{2n} M_{2n+4}; Cauchy–Schwarz gives only opposite upper bound with coefficient 1.
Unimodal H=gamma_ref I cannot represent multiple heights. Identity E_spec and zero E_NS cannot match nonzero mode. Earlier constructor with arbitrary rho collapse is inconsistent; do not instantiate.

## II.062 Veritas Traciae
Independent classical explicit formula for g smooth compact support, h(t)=integral g(v)e^(itv)dv:
W(g)=h(i/2)+h(-i/2)+(1/(2pi)) integral h(t)[Re Gamma'/Gamma(1/4+it/2)-log pi]dt -sum Lambda(n)/sqrt(n)[g(log n)+g(-log n)].
Equals sum over zeros h(-i(rho-1/2)), with multiplicities; no RH assumed.
Do not define archimedean term as trace minus prime sum. That is tautological. Single profile equality does not imply spectral identification. Regularized trace is not necessarily positive on positive operators.
Finite trace sum of exp(i gamma_j v) is smooth bounded. Test g_eps=chi((v-log p)/eps), chi(0)=1, supported near one atom. Finite trace O(eps) and polar/archimedean contributions O(eps) away from zero, prime atom constant. Limit W=-log(p)/sqrt(p) nonzero. Thus finite trace cannot equal full explicit formula.
F(w)=Xi(i sqrt w) entire order 1/2, F(0)>0. Pair nonzero Xi zeros ±lambda_j with multiplicity; Hadamard gives F/F(0)=prod(1+w/lambda_j²), sum |lambda_j|^-2 finite. R=F'/F=sum 1/(lambda_j²+w).
If independently constructed positive invertible selfadjoint A has trace-class inverse and R(w)=Tr(A+w)^-1 for all w>0, integration + normalization gives F=F(0)det(I+w A^-1). All F zeros negative; all Xi zeros real. Conditional criterion only.

## II.063 research frontier — Mensura Stieltjes
Prove independently that R is a positive Stieltjes transform. Do not define measure using already-real zeros. Investigate inverse moments from Taylor coefficients and Hankel tests. No finite truncation suffices.
NS3D separate: derive a priori integral excess bound for arbitrary admissible data, continuation and coverage, not just existence of a special dissipative state.
## Certification
ClausuraAudit_II055_II062.lean: 22 scalar candidate theorems, commit e25bcd6f45cd0b4bff797a6e823fd33dd2232037. Not compiled here. Infinite analytic results not formalized by scalar module. This document consolidates essential derivations and corrections; does not contain original artwork or complete transcripts.
