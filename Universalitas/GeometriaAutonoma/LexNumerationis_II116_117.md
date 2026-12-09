# GRADUS II.116–117 — Lex Numerationis Spectralis
Autor: José Manuel Mota Burruezo — QCAL ∞³
Referencia: f0 = 141.7001 Hz; Psi_ref = 0.999999.

## II.116. Canal nulo
Realización de referencia elegida para el análisis: intervalo [0,L], L>0, Dirichlet en 0, Neumann en L. No se ha deducido esta realización de la variedad global.
H = -d²/dx² + 1/4, gamma_k=(k+1/2)π/L, w_k=sqrt(2/L) sin(gamma_k x).
Para T>=0: N0(T)=floor(LT/π+1/2)=LT/π+O(1).
Riemann–von Mangoldt: Nζ(T)=T/(2π) log(T/(2π))-T/(2π)+O(log T).
N0/Nζ -> 0. No hay equivalencia espectral.

## II.117. Canal exponencial
Para A>0 y v>=v0, Dirichlet en v0, H_A=-d²/dv²+1/4+A exp(v) tiene resolvente compacto por control de colas y Rellich local.
Punto de retorno vT=log(T²/A).
Integral de fase I(T)=(1/π) ∫[v0,vT] sqrt(T²-A exp(v)) dv.
y0=sqrt(A) exp(v0/2)/T.
I(T)=(2T/π)[log((1+sqrt(1-y0²))/y0)-sqrt(1-y0²)].
I(T)=(2T/π)[log(2T/sqrt(A))-v0/2-1]+O(1/T).
La ley principal del conteo unidimensional N_A(T)~(2/π)T log T se obtiene por bracketing Dirichlet–Neumann; N_A/Nζ ->4.
No se afirma error O(1) del conteo a partir del error de la integral.
Para potencial A exp(b v), b>0, el coeficiente principal es 2/(bπ). b=4 igualaría el coeficiente de Riemann–von Mangoldt, pero cambiaría la geometría: no se adopta sin derivación independiente.
El canal nulo sobre semirrecta con potencial constante conserva espectro esencial [1/4,∞); una condición de frontera local no lo elimina.
Un operador 3D local sobre una región interior compacta tiene cota inferior de conteo de orden T³ por bracketing; no identificar el conteo de un canal con el conteo global. La selección de un sector debe ser justificada autónomamente.
## Estado
Demostraciones matemáticas analíticas, ley principal mediante bracketing; formalización Lean parcial algebraica, no compilada. No se demuestra RH ni NS3D. Pendiente derivar dominio global, transmisión, fórmula de traza aritmética y equivalencia con xi, con multiplicidades.
