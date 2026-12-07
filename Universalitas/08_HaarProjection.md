# Projectio Haariana — II.010–II.011

## Hypotheses
G compact Hausdorff group with normalized Haar probability measure; U a strongly continuous unitary representation on a complex Hilbert space H.

## Proof
Define P v = integral_G U(g)v dμ(g), a Bochner integral of a continuous bounded function. Left invariance gives U(h)Pv=Pv. For invariant v, Pv=v by normalization. Thus P²=P and its image is the invariant subspace. Inversion preserves normalized Haar measure on a compact group, and U(g)*=U(g^-1); integrating inner products gives P*=P. Hence P is the orthogonal projection.

For a continuous nontrivial unitary character χ, its average a satisfies χ(h)a=a for every h. Choose h with χ(h)≠1; cancellation gives a=0. The trivial character averages to 1.

## Adelic obstruction
The additive solenoid A_Q/Q is compact; the full idele class group C_Q=A_Q^×/Q^× is not. Its norm-one subgroup is compact. Diagonal rational elements, including primes, represent the identity in C_Q. Haar invariance alone does not distinguish primes from composites.

The local idele a^(p), with component p at the p-adic place and 1 elsewhere, has norm 1/p, so -log norm((a^(p))^k)=k log p. Mixed products also survive. Prime-power selection is not a consequence of Haar averaging.

For Re(s)>1 the absolutely convergent Euler product gives log ζ(s)=sum_p sum_{k≥1} p^(-ks)/k, using the branch determined by this series. Differentiation on compact subsets gives -ζ'/ζ=sum_p sum_{k≥1} log(p) p^(-ks). The logarithm separates local factors; an independently derived geometric determinant factorization remains an open obligation.

## Formal scope
08_HaarProjection.lean contains the algebraic cancellation and fixed-point projection consequences under explicit hypotheses. It does not formalize Bochner integration, Haar existence, self-adjointness, or the adelic trace formula. Kernel verification pending. No claim about RH.
