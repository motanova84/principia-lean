# GRADUS II.083 — DerivataFortis

José Manuel Mota Burruezo · QCAL ∞³

Estado: argumento analítico para el modelo diagonal; formalización Lean pendiente de certificación.

De \(|e^{-ix}-1|\le |x|\) (integración de la derivada a lo largo del segmento real) se obtiene, para \(t\ne0\),
\[
|\Delta_k(t)|=\left|\left((e^{-it\gamma_k}-1)/t+i\gamma_k\right)u_k\right|\le 2|\gamma_k u_k|.
\]
Esto incluye \(\gamma_k=0\). Cada coordenada converge a cero; la serie dominante \(\sum_k4|\gamma_k u_k|^2\) converge para \(u\in D(H)\). Por convergencia dominada, \(\|(U(t)u-u)/t+iHu\|\to0\).
Equivalentemente, elegir N con cola de Hu menor que epsilon/4, acotar error de cola por dos veces esa norma y controlar la suma finita por continuidad escalar.
Si \(u\in D(H^2)\), el resto integral de Taylor da \(|e^{-ix}-1+ix|\le x^2/2\), luego \(\|(U(t)u-u)/t+iHu\|\le |t|\|H^2u\|/2\).

## Alcance geométrico
La métrica de referencia es ds²=e⁻ᵛdu²+dv²+Φ²e⁻ᵛdz², v=ln x, Φ=(1+√5)/2. f₀=141.7001 Hz y Ψ=0.999999 son parámetros de referencia. No se ha derivado γ de la métrica ni demostrado equivalencia unitaria con un operador geométrico autónomo.
