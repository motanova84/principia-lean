# II.034 — Restitutio Metrica
Autor: José Manuel Mota Burruezo. Parámetros QCAL: f0=141.7001 Hz, Ψ objetivo=0.999999.

En el recubridor R³, g=dv²+e^(-v)du²+Φ²e^(-v)dz², Φ>0. det g=Φ²e^(-2v); volumen Φe^(-v) du dv dz. La semidensidad normalizada w=e^(-v/2) satisface w(log n)=1/sqrt(n), n>0, y w(v)w(-v)=1. Uψ=sqrt(Φ)wψ es unitaria hacia L² plano. J=U^-1 R U, Jψ(v)=e^vψ(-v), es involución unitaria autoadjunta. T_tψ=e^(t/2)ψ(v-t) es grupo unitario fuertemente continuo con generador H=-i(∂v-1/2), dominio U^-1 H¹ en v, JHJ=-H. La reflexión simple no es isometría métrica.
Con y=e^(v/2), X=u/2, Z=Φz/2, g=4(dX²+dZ²+dy²)/y²: K=-1/4, Ric=-g/2, R=-3/2. No es periódica en v. Δ_g=∂v²-∂v+e^v(∂u²+Φ^-2∂z²). U(-Δ_g)U^-1=-∂v²+1/4-e^v(∂u²+Φ^-2∂z²). Modo transversal (m,k): B=m²+k²/Φ², L=-∂v²+1/4+B e^v. A energía 1/4+T² y B>0, solución decreciente K_{2iT}(2sqrt(B)e^(v/2)). En recta completa no hay espectro discreto por este mecanismo. El 1/4 geométrico no equivale al argumento Gamma de Riemann–Siegel.

La semidensidad reproduce el peso aritmético pero no demuestra una fórmula orbital: conjugación unitaria conserva la traza ordinaria. La realización positiva de Weil es una hipótesis pendiente. Para perfiles complejos h=φ* * φ, h(-t)=conj(h(t)), no necesariamente par. Estado: derivación analítica; RestitutioMetrica.lean formaliza solo identidades algebraicas, compilación por verificar.
