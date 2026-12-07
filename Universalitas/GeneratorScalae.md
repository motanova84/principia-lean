# II.021 — Generator Scalae
Author: José Manuel Mota Burruezo. Mathematical development; kernel audit pending.

On L²(R+,dx), Wψ(u)=exp(u/2)ψ(exp u) is unitary onto L²(R,du), and conjugates -i(x∂x+1/2) to -i∂u. On the full line the latter is essentially self-adjoint on C_c^∞, with closure domain H¹(R), continuous spectrum R and deficiency indices (0,0). The deficiency solutions exp(∓u) are not square integrable on the full line. In x coordinates they are x^(-1/2∓1).

On [a,b], 0<a<b, let L=log(b/a)>0 and t=log(x/a). The minimal momentum has indices (1,1); the maximal adjoint domain is H¹(0,L). For every real θ, the domain Dθ={f∈H¹(0,L): f(L)=exp(iθ)f(0)} gives a self-adjoint realization: integration by parts proves symmetry, and testing the adjoint boundary form against arbitrary f(0) forces the identical boundary condition on the adjoint domain. In x coordinates this is sqrt(b)ψ(b)=exp(iθ)sqrt(a)ψ(a).

Solving -if'=γf gives γ_k=(2πk+θ)/L, k∈Z, and normalized modes f_k(t)=L^(-1/2)exp(iγ_k t). Completeness follows from Fourier basis after multiplication by exp(iθt/L). Thus ψ_k(x)=(Lx)^(-1/2)exp(iγ_k log(x/a)). Reflection t↦L-t maps Dθ to D_{-θ} and anticommutes with momentum; it preserves the domain precisely for θ=0 or π modulo 2π.

Positive eigenvalue counting Nθ(T)=LT/(2π)+O(1) differs from Riemann–von Mangoldt Nξ(T)=T/(2π) log(T/(2π))-T/(2π)+O(log T). No fixed L or θ closes this discrepancy. Energy-dependent cutoff is not a single self-adjoint operator domain.

For real γ, 1-1/(1/2+iγ)=(γ+i/2)/(γ-i/2), the inverse of the conventional Cayley transform (γ-i/2)/(γ+i/2). Self-adjointness gives both unitary transforms by the spectral theorem. To apply this to arbitrary zeros ρ one must independently prove that -i(ρ-1/2) belongs to the spectrum. No RH claim.

On the full line, scale generator has no discrete eigenvalues; compact logarithmic interval has discrete arithmetic progression, not Riemann spectrum. A separate confining model is needed. The reference frequency 141.7001 Hz is not derived by these identities.
