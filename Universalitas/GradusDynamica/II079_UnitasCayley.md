# GRADUS II.079 — UnitasCayley

José Manuel Mota Burruezo · QCAL ∞³

Estado: argumento analítico para el modelo diagonal; formalización Lean pendiente de certificación.

Definimos \(c_k=(\gamma_k-i)/(\gamma_k+i)\). Su conjugado es \(c_k^{-1}=(\gamma_k+i)/(\gamma_k-i)\). Por cancelación, \(\bar c_k c_k=1\).
\(U_C u=(c_k u_k)_k\) y \(V u=(\bar c_k u_k)_k\) son lineales y preservan la norma, pues \(|c_k|=1\).
Por Cauchy–Schwarz la serie del producto interno converge absolutamente, y \(\langle U_Cu,U_Cv\rangle=\sum_k\bar c_k c_k\bar u_kv_k=\langle u,v\rangle\).
Las identidades \(VU_C=U_CV=I\) son coordenadas; luego \(V=U_C^*\). También \(U_C=I-2iS_+\).
Nota histórica: II.079 también designaba una futura construcción geométrica; no se renumera aquí.

## Alcance geométrico
La métrica de referencia es ds²=e⁻ᵛdu²+dv²+Φ²e⁻ᵛdz², v=ln x, Φ=(1+√5)/2. f₀=141.7001 Hz y Ψ=0.999999 son parámetros de referencia. No se ha derivado γ de la métrica ni demostrado equivalencia unitaria con un operador geométrico autónomo.
