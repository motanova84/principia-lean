# II.014 — Connexio Circuiris
## Scope
Candidate metric on T² × I, not a derivation from physical data or an isometric embedding of the illustration. Let a,b>0 and A be smooth functions of z.
g=dz²+a²(du+A dv)²+b²dv². The involution (-u,-v,z) preserves g.
The torus block has determinant a²b² and inverse entries a⁻²+A²b⁻², -A b⁻², b⁻². Volume density ab is independent of A.
## Connection and curvature
Orthonormal frame e1=a⁻¹∂u, e2=b⁻¹(∂v-A∂u), e3=∂z. Set h=a'/a, k=b'/b, c=a A'/b.
The brackets are [e3,e1]=-h e1, [e3,e2]=-c e1-k e2, [e1,e2]=0.
The shape matrix of the flat torus slices is S=[[h,c/2],[c/2,k]]. The frame connection along e3 is Ω=[[0,-c/2],[c/2,0]]. The radial curvature matrix is -(S'+ΩS-SΩ+S²); tangential sectional curvature is -det S.
Thus K13=-h'-h²+c²/4, K23=-k'-k²-3c²/4, K12=-hk+c²/4.
Ric11=-h'-h²-hk+c²/2; Ric22=-k'-k²-hk-c²/2; Ric33=-h'-k'-h²-k²-c²/2; Ric12=-c'/2-hc; Ric13=Ric23=0.
Scalar curvature R=-2(h'+k'+h²+k²+hk)-c²/2.
For a=b=Φ z, Ric33=-c²/2, Ric22=-1/z²-c²/2. Twist alone cannot yield uniformly positive Ricci curvature in this model.
## Transport
div_g X=(ab)⁻¹[∂u(ab X^u)+∂v(ab X^v)+∂z(ab X^z)]. Every X=U(z)∂u+V(z)∂v is divergence-free. This does not imply it is a Navier–Stokes solution.
The connection form η=du+A dv has curvature dη=A' dz∧dv. Horizontal lift at fixed z has Δu=-2π A(z) modulo 2π around the v circle. A constant A can have nontrivial holonomy despite zero curvature.
## Scalar Laplacian
Δ_g=∂z²+(h+k)∂z+a⁻²∂u²+b⁻²(∂v-A∂u)².
For mode exp(i(mu+nv)), conjugating by sqrt(ab) gives -∂z² + m²/a²+(n-Am)²/b²+(sqrt(ab))''/sqrt(ab).
This is a scalar operator, not the Hodge Laplacian on divergence-free vector fields. Boundary conditions, completeness, Sobolev estimates and nonlinear continuation remain separate obligations.
## Status
Analytic calculations; independent kernel verification pending. No claim of RH or global regularity of 3D Navier–Stokes. No physical derivation of the reference frequency.
