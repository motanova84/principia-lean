# PRINCIPIA COSMOLOGICA COHERENTIA — LIBER II
## CONSOLIDATIO MAGNA II.095–132
Autor: José Manuel Mota Burruezo · QCAL ∞³
Referencia de proyecto: f0=141.7001 Hz; Psi_ref=0.999999. No son resultados físicos derivados.

### I. Clausura spectralis
[II.095](../ClausuraSpectralis/II095_CorrelatioCruciata.md)–[II.100](../ClausuraSpectralis/II100_Mensura.md).
En l², H_gamma diagonal máximo con dominio {u: gamma*u en l²}, gamma real. U(t)=exp(-itH). Promedio desplazado A_T,omega=(1/T)int exp(it omega)U(t)dt converge fuertemente a P_{gamma=omega}. Para u,v, coeficientes conj(u_k)v_k absolutamente sumables por Cauchy–Schwarz. La cola se controla por suma de módulos, no módulo de suma. Reflexión vertical 1-conj(s)=s iff Re(s)=1/2. Medidas empíricas finitas de masa uno y traza de compresión, no traza global. No se identifica el espectro con ceros.

### II. Geometria autonoma
[II.101–115](../GeometriaAutonoma/README.md), [variantes II.112–117](../GeometriaAutonoma/CanalisNullus_II112_117.md).
g=diag(e^-v,1,Phi²e^-v), det=Phi²e^-2v, dvol=Phi e^-v du dv dz. Curvatura local -1/4 mediante y=e^(v/2), X=u/2, Z=Phi z/2. Laplaciano e^v(∂u²+Phi^-2∂z²)+∂v²-∂v.
A_mn=m²+Phi^-2 n²; A=0 iff m=n=0. Para toros de período 2pi, w=sqrt(Phi)e^-v/2 phi (modo transversal normalizado). H_A=-∂v²+1/4+A e^v.
Forma gradiente clausurable en región regular por integración por partes. Friedrichs depende del dominio elegido; interfaz global pendiente. Dos ramas idénticas con continuidad de phi y flujo nulo total: en w, continuidad y d_++d_-+(w_++w_-)/2=0. Impar Dirichlet, par Robin w'+w/2=0. No afirmar unión física ni autoadjunción global sin definir dominio.
A>0, semirrecta v>=v0: Dirichlet confina; Bessel K_{2i gamma}(2 sqrt(A)e^(v/2)), condición de frontera determina raíces. A=0 conserva continuo en semirrecta; Robin par admite energía 0. En R, potencial >=1/4 y sucesiones de Weyl en -infty dan esencial [1/4,infty).
Modelo finito DN: gamma_k=(k+1/2)pi/L, N_0(T)=floor(LT/pi+1/2). Red radial finita: N(T)=longitud_total*T/pi+O(1). No coincide con N_zeta~T log(T)/(2pi).
[Conteo radial](../GeometriaAutonoma/LexNumerationis_II116_117.md): para A exp(bv), b>0, conteo de un canal ~2T log(T)/(b pi); b=1 tiene factor 4; b=4 solo iguala coeficiente principal, no se deriva de la métrica. Conteo 3D local elíptico >= orden T³ si se supone espectro discreto. P0 promedio de Haar reduce operador solo si dominio preserva simetría.

### III. Lux et logos
[II.118–126](../LuxUnitatis/README.md). Extensión lorentziana propuesta dS²=-c²dt²+g. Radial nulo dv/dt=±c en unidades compatibles; t coordenado, no propio. x=x0 exp(v-v0). Nodos ln p incorporados, no deducidos del flujo. Exp isomorfismo R,+ a R_+,×; independencia Q de ln p se sigue de factorización única.
z_p(s)=exp(-s ln p), |z_p|=p^-Re(s). Para Re(s)>0, p>=2, R_p=(1-z_p)^-1 y log R_p=sum z_p^r/r. -R'_p/R_p=sum ln(p) z_p^r. Lambda(p^r)=ln p. Producto global y derivada logarítmica absolutamente convergentes solo para Re(s)>1. Peso p^-r/2 proviene algebraicamente de raíz de densidad relativa; no demuestra amortiguamiento electromagnético. Mellin gaussiana recupera pi^-s/2 Gamma(s/2) por sustitución; origen geométrico del núcleo aún pendiente.
Fórmula explícita clásica [II.126](../LuxUnitatis/II126_WeilGuinand.md). Alturas z_rho=-i(rho-1/2) inicialmente complejas. Polos de zeta completada, no xi. Signo primo negativo. No imponer RH.

### IV. Memoria et relatio
[II.127–129](../LuxUnitatis/II127_Positivitas.md). Para a en C_c^infty, K(v)=int a(u+v)conj a(u)du, K(0)=||a||², |K(v)|<=K(0), Fourier K=|Fourier a|² en R. Si supp a subset [-L,L], solo p^r<=exp(2L) pueden aportar. En C usar F(z)conj(F(conj z)), no |F(z)|².
Operador positivo finito sum w(I-T_l)* (I-T_l), w=ln p/p^(r/2), tiene diagonal divergente al retirar cortes. Restar divergencia no conserva positividad.

### V. Spectrum et unitatis
[II.130](../LuxUnitatis/II130_EnergiaArchimedeana.md), [II.131](../LuxUnitatis/II131_Equatio.md), [II.132](../LuxUnitatis/II132_Dominatio.md).
J(v)=e^-v/2/(1-e^-2v), v>0. Re digamma(1/4+it/2)-digamma(1/4)=2int J(v)(1-cos(tv))dv. C=digamma(1/4)-ln pi=-EulerGamma-pi/2-3ln2-ln pi.
M±=int a(v)e^(±v/2)dv.
Q_W=2Re(M+ conj M-)+C||a||²+int J(v)||a-T_v a||²dv-2sum ln(p)p^-r/2 Re K(r ln p).
Convergencia: J~1/(2v), diferencia <=v||a'||; al infinito J~e^-v/2, diferencia <=2||a||. Usar parte par de h(z)=F(z)conj F(conj z) para la fórmula explícita. La positividad universal de Q_W equivale a RH por criterio de Weil y sigue abierta. No se deriva de positividad diagonal o local.
### VI. Certificatio
Este es un documento maestro de síntesis e índice, no transcripción íntegra. Fuentes históricas abreviadas o reconstruidas, no certificadas. No se han resuelto RH ni NS3D. La construcción física tampoco está validada. Mantener variantes de numeración sin sobrescribir. Recuperación literal, laboratorio, láminas, hashes y compilación son obligaciones distintas. 
