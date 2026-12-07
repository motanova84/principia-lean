# II.029 — Lex Unica Circuiris
Analytic development. Lean certification pending.

The proposed <Jψ,Dψ> is not automatically positive: if J commutes with positive D, a negative-parity state has negative expectation; if J anticommutes with self-adjoint D on an invariant domain, JD is skew-adjoint there. Use a sum of squares instead.

On Mε=T²×R, ε>0, take r=Φ sqrt(z²+ε²), g=dz²+r²(du²+dv²), angles period 2π. Volume r² du dv dz. Reflection (u,v,z)↦(-u,-v,-z) is an isometry. The central torus area is 4π²Φ²ε². Radial sectional curvature -ε²/(z²+ε²)², tangential curvature -z²/(z²+ε²)², so Ricci is nonpositive, not a proved positive damping mechanism.

Define the scalar quadratic form qε(f)=∫(|∇f|²+Φ² z² |f|²)dvol + α||P−f||², α≥0, on H¹(Mε) intersect {zf∈L²}. It is densely defined and closed in its form norm. The first representation theorem gives a nonnegative self-adjoint operator Kε, formally -Δg+Φ²z²+αP−. It commutes with J by form invariance. This is a second-order operator, not the first-order scale generator.

Under unitary multiplication f↦r f to flat product measure, radial part is -∂z²+r''/r, with r''/r=ε²/(z²+ε²)²≥0. Angular part is -r⁻²(∂u²+∂v²). Completing the square ∫|F'+Φ z F|²≥0 yields ∫(|F'|²+Φ²z²|F|²)≥Φ||F||², first for compact support then closure. Thus qε≥Φ||f||², in dimensionless units. The constant is a lower bound, not a claim of sharpness. Ricci is not needed for this scalar bound. A nonzero L² state cannot be supported on the volume-null neck; potential penalization controls dispersion but does not force exact localization.

If a differentiable nonnegative E obeys E'≤-κE+CE³, κ,C>0, E(0)<sqrt(κ/C), then E≤E(0) by a first-exit/comparison argument and E(t)≤E(0) exp(-(κ-CE(0)²)t) throughout its existence interval. This is conditional on the balance, not arbitrary-data NS regularity. At E above threshold the inequality alone does not ensure decrease.

Neither the form construction nor its gap establishes the Weil trace identity. The supplied LexUnica structure assumes self-adjointness, throat minimum and nonlinear absorption; its combined theorem is conditional. No identification of Riemann zeros, no global NS proof, and no derivation of physical 141.7001 Hz or coherence target. No Lean compilation claimed.
