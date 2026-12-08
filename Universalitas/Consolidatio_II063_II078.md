# PRINCIPIA — LIBER II — UNIVERSALITAS
## Consolidatio II.063–II.078
José Manuel Mota Burruezo · QCAL ∞³ · TUYOYOTU
Reference parameters: f₀ = 141.7001 Hz; Ψ target = 0.999999. These are model parameters, not proven universal constants.

### II.063–066: Weil, regularization and locality
For φ ∈ C_c^∞(R), g = tildeφ * φ, h(t) = ∫g(v)e^{itv}dv. The genuine explicit formula is
W(g) = h(i/2)+h(-i/2) + (1/2π)∫ h(t)[Re ψ(1/4+it/2)−log π]dt − Σ_{n≥2} Λ(n)/√n [g(log n)+g(−log n)].
Poles belong to the completed zeta before multiplication by s(s−1), not to entire xi.
Put k(v)=exp(−v/2)/(1−exp(−2v)), C=−EulerGamma−π/2−3log2−logπ.
Then WΓ(g)=C g(0)+∫₀∞ k(v)[2g(0)−g(v)−g(−v)]dv.
This follows from the digamma integral with substitution t=2v and ψ(1/4)=−EulerGamma−π/2−3log2.
For T_v φ(r)=φ(r−v), N=||φ||², D(v)=||T_v φ−φ||²=2N−2Re g(v).
Let a_n=Λ(n)/√n, S_M=Σ_{2≤n≤M}a_n. Prime contribution = Σ a_n D(log n)−2S_M N.
For compact support diameter L, cancellation is exact once M>exp L. S_M~2√M by PNT. The raw positive energy diverges; subtraction need not preserve positivity.
Polar term = 2 Re(conj B_- B_+), B_±=∫φ(v)e^{±v/2}dv.
For L<log2 prime term vanishes. Center support by translation. Polar term ≥−4sinh(L/2)N. Γ term ≥[C+J(L)]N, J(L)=log((1+e^{-L/2})/(1−e^{-L/2}))+2atan(e^{-L/2}).
Thus W(g)≥[C+J(L)−4sinh(L/2)]N; constant diverges as L→0. This is local only.
Bilateral multiplier Bφ=(e^{-v/2}φ,e^{v/2}φ)/√2 has norm²=∫cosh(v)|φ|²dv≥||φ||² on dense weighted domain. Not translation invariant, hence not Weil. Under RH, W is a discrete spectral sampling form; spectral-gap test functions and compact smooth approximation in Schwartz topology show no uniform positive L² lower bound on C_c^∞.
### II.067: Memoria Interactionum
φ_j=T_{x_j}χ, g₀=tildeχ*χ. G_ij=W(g₀(·−(x_j−x_i))). W(tildeφ*φ)=c* G c for φ=Σ c_j φ_j.
Prime entries = −Σ a_n[g₀(log n−d)+g₀(−log n−d)], d=x_j−x_i.
For positive diagonal D, G=D^{1/2}(I+K)D^{1/2}, K=D^{-1/2}(G−D)D^{-1/2}. PSD iff λ_min(K)≥−1. For 2×2 Hermitian matrix with positive diagonal a,d, criterion |b|²≤ad. No universal cross-term estimate established.
### II.068–069: Consistentia Circuitus / Fibra Espectral Universal
Original collapse field ∀ρ,ψ,ω, E_spec ψ=E_NS ω ⇒ Φ²(Reρ−1/2)²=0 is inconsistent: choose ρ=1/4, ψ=ω=0; linear maps send zero to zero, Φ²/16>0.
Universal quantification over arbitrary ξ is also inconsistent (ξ=0). Fix genuine Riemann xi.
λ(ρ)=−i(ρ−1/2), Im λ=−(Reρ−1/2), GΦ=Φ²(Im λ)².
For symmetric H on a linear dense domain D, define fiber Fρ={u∈D: u≠0, Hu=λ(ρ)u}. Symmetry yields (conj λ−λ)||u||²=0, hence Im λ=0. Universal nonempty fiber for actual zeros remains unproved.
Hydro defect D_NS=max(0,P−νD). Balance E′+νD≤P gives E′≤D_NS. If time integral of D_NS finite then E(T)≤E(0)+∫D_NS; continuation requires appropriate PDE hypotheses. No proof of global regularity from selected states.
### II.070–073: finite modal model
II.070 standalone source not supplied; preserve numbering gap. For real data γ, Hγ=diag(γ_k) on C^n, canonical eigenvectors e_k. If ρ_k=1/2+iγ_k then λ(ρ_k)=γ_k; sum of throat defects is zero and Tr h(Hγ)=Σ h(γ_k). If each P_k≤ν_kD_k and balance holds then Σ E′_k≤0. These statements assume critical-line inputs; no arithmetic discovery, no nonlinear energy additivity proved.
### II.074–078: diagonal maximal operator
H=ℓ²(N;C), D(Hγ)={u:Σγ_k²|u_k|²<∞}, (Hγu)_k=γ_k u_k. Real γ arbitrary, possibly unbounded.
Domain linear; finite sequences dense; symmetry from absolutely convergent inner product sums by Cauchy–Schwarz. Graph norm²=Σ(1+γ_k²)|u_k|². Coordinate convergence proves closed graph. Truncations converge in graph norm, so c00 is a core.
Adjoint: if w∈D(H*) with y=H*w, test e_k to get y_k=γ_k w_k. Thus w∈D(H) and H*=H. Restriction to c00 essentially selfadjoint.
For λ=a+ib, b≠0, Rλy=(y_k/(γ_k−λ))_k. ||Rλ||≤1/|b|, ||HRλ||≤1+|λ|/|b|. In particular at ±i both range conditions hold and deficiency spaces vanish.
Spectrum = closure of {γ_k}; outside closure use inverse diagonal bounded by reciprocal distance; inside closure use canonical approximate eigenvectors. Exact resolvent norm = 1/dist(λ,σ(H)).
Compact resolvent iff |γ_k|→∞, since entries 1/(γ_k−i)→0. Truncation error in operator norm = sup_{k≥N}(1+γ_k²)^(-1/2).
For symmetric H and nonzero u in domain, r=(H−λ)u. Im⟨u,r⟩=−Im λ ||u||², hence |Im λ|≤||r||/||u||. Thus GΦ≤Φ²||r||²/||u||². Approximate modes with vanishing normalized residual suffice to force critical line. Does not construct these modes from xi.
### Boundary II.079
Construct H autonomously from metric g=e^{-v}du²+dv²+Φ²e^{-v}dz² and prime lengths, with domain, spectral counting and trace identity derived independently. No arbitrary assignment of zero heights or subtraction defined to force equality. RH and NS3D remain open in this corpus.
### Certification
Analytic arguments above; Lean candidates are not certified by this document. The previously supplied deficiency proof must cancel the nonzero factor on the correct side (resolve_left when factor precedes w_k); lp API signatures need compilation. Remove tautological imaginary_residual_bound. No claim of compilation or global closure.
