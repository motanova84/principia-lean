# Consolidatio Dynamica — II.078–II.083

JMMB · QCAL ∞³. Reference parameters f0=141.7001 Hz, Psi=0.999999. Analytic consolidation of supplied candidates; Lean compilation not certified. The prior Ancora remains open. Number II.079 here refers to Cayley unitarity, not the autonomous geometric construction reserved by Consolidatio_II063_II078.md; numbering conflict requires reconciliation.

## Diagonal operator
For arbitrary real sequence gamma, H on ell² has maximal domain D={u: gamma*u in ell²}. Finite sequences are dense. Testing the adjoint against canonical basis gives H*=H on D. Truncation converges in graph norm, hence the finite-support restriction is essentially selfadjoint.

## II.078–079
Use S±=(H±iI)^(-1), avoiding ambiguity with R(z)=(H-zI)^(-1). Coordinate multipliers 1/(gamma_k±i) have absolute value <=1; gamma_k/(gamma_k±i) also has absolute value <=1, proving range in D. Both inverse identities hold on appropriate domains. Cayley multiplier c=(gamma-i)/(gamma+i) has modulus one and inverse conjugate; multiplication by c is linear, preserves inner products and is onto with explicit inverse. Thus U_C=I-2i S+.

## II.080
The supplied synthesis assumes hplom, which already implies Re rho=1/2, and hNS, which already implies P<=nu D. The arbitrary xi and unused _hceros premise do not establish arithmetic completeness. The theorem statement does not include adjoint deficiency despite its introductory description. No proof of RH or global NS3D follows. Separate analytic operator theorem from conditional application lemmas.

## II.081–083
U(t)u has coordinates exp(-it gamma_k)u_k. Unitary group law holds coordinatewise; strong continuity follows by dominated convergence with summable bound 4|u_k|² on squared differences. Domain invariance and H U(t)=U(t) H follow coordinatewise. The derivative on D is -iHu: the scalar inequality |exp(-ix)-1|<=|x| yields |((exp(-it gamma_k)-1)/t+i gamma_k)u_k|<=2|gamma_k u_k| for t!=0 (including gamma_k=0). Squared bound is summable. Dominated convergence proves strong differentiation. Conversely, if the strong difference quotient converges to w, continuous coordinate evaluation gives w_k=-i gamma_k u_k. Since w is in ell², u belongs to D. Thus the strong generator has precisely maximal domain D, not merely a subset. For u in D(H²), Taylor integral remainder gives norm error <= |t|/2 * ||H²u||.

## Lean audit gates
Supplied code is a candidate, not a compiled certificate. Check actual lp and Memℓp signatures, norm comparison hypotheses, inner product convention, finite-support sums, real scalar derivatives into complex space, and slope/filter API. In II.083 the final tail proof can be shortened by proving the general dominated-series lemma. Add explicit linear maps, domain membership for resolvents, inverse identities, adjoint/domain equality and the converse generator theorem. Audit all exported theorem axioms, not only selected declarations. Strip trailing signature text outside comments and normalize Unicode line separators if importing raw chat code. Preserve historical source separately from corrected candidates.

## Geometry boundary
No derivation of gamma from the warped metric, no unitary equivalence to a geometric operator, and no arithmetic trace identity is established here. f0 and Psi remain reference parameters. Do not equate conservation of Hilbert norm with nonlinear fluid energy conservation.

Status: analytic results established for real diagonal model; supplied Lean modules uncompiled; original geometric and arithmetic bridges open. This record is a new synthesis, not a replacement of historical sources.
