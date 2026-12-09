# DYNAMICA RESTITUTIONIS ROBUSTA — Addendum II.145
Autor del proyecto: José Manuel Mota Burruezo. QCAL. f0=141.7001 Hz; Psi_ref=0.999999.
Modelo propuesto, no derivado de Maxwell–Cartan. Continuación de CONFLUENTIA_II142_145.md.
## Hipótesis y región invariante
En las quince coordenadas angulares fundamentales, phi'_k=-kappa sin(phi_k)+eta_k(t), kappa>0, eta medible esencialmente acotada por sigma>=0. Soluciones absolutamente continuas únicas por Lipschitz global en phi. Para 0<r<pi/2 y sigma<=kappa sin r, la caja [-r,r]^15 es positivamente invariante: las derivadas en sus fronteras apuntan hacia dentro o son tangentes; equivalentemente comparación escalar.
## Estimación robusta
Dentro de la caja, sin(x)/x>=sin(r)/r para 0<|x|<=r. Sea a=kappa sin(r)/r>0. La derivada superior de |phi_k| satisface d|phi_k|/dt<=-a|phi_k|+sigma casi en todas partes. Integrando: |phi_k(t)|<=exp(-at)|phi_k(0)|+(sigma/a)(1-exp(-at)). R(t)=max_k |phi_k(t)| satisface la misma cota con R(0). D=(1/30) sum (1-cos phi_k)<=R(t)^2/4. Psi_conc=1-D.
## Tolerancia QCAL
epsilon=10^-6, r*=2 asin sqrt(epsilon) ~=0.002000000333 rad. En la caja r*, D<=epsilon exactamente. Si sigma/kappa<=sin r*=2 sqrt(epsilon(1-epsilon)), la coherencia permanece >=0.999999 desde cualquier estado inicial en esa caja. Esta es condición suficiente, no necesaria; una cota promedio D<=epsilon no implica pertenencia a la caja. Las tasas kappa y sigma tienen unidades s^-1 para ángulos adimensionales; no identificar kappa con f0 sin derivación.
## Energía
D' = -(kappa/30) sum sin²(phi_k) + (1/30) sum eta_k sin(phi_k). Young da D'<=-(kappa/60)sum sin²(phi_k)+sum eta_k²/(60 kappa). En caja r, D'<=-kappa(1+cos r)D/2+sigma²/(4 kappa). No se garantiza monotonía con perturbación. El límite superior de D por esta cota es sigma²/[2 kappa²(1+cos r)]. Si eta=0 recupera la dinámica ideal y su estimación más fuerte.
## Alcance
Resultados analíticos para ODE elegida, no prueba de física del colector. No deducen dT ni identidad espectral xi. Formalización completa de ODE, invariancia y estimaciones pendiente. No reservar numeración nueva del autor.
