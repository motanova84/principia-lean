# GRADUS II.078 — ResolventiaContractiva

José Manuel Mota Burruezo · QCAL ∞³

Estado: argumento analítico para el modelo diagonal; formalización Lean pendiente de certificación.

Sea \(H_\gamma u=(\gamma_k u_k)_k\), con \(\gamma:\mathbb N\to\mathbb R\), en \(\ell^2\) y dominio maximal \(D=\{u:\gamma u\in\ell^2\}\).
Definimos \(S_\pm=(H_\gamma\pm iI)^{-1}\) por \((S_\pm y)_k=y_k/(\gamma_k\pm i)\).
Como \(|\gamma_k\pm i|^2=1+\gamma_k^2\), los denominadores son no nulos. Sumando cuadrados:
\[
\|S_\pm y\|^2=\sum_k |y_k|^2/(1+\gamma_k^2)\le\|y\|^2.
\]
Asimismo \(\|H_\gamma S_\pm y\|^2=\sum_k\gamma_k^2|y_k|^2/(1+\gamma_k^2)\).
Esto prueba pertenencia a D y la identidad gráfica \(\|S_\pm y\|^2+\|H_\gamma S_\pm y\|^2=\|y\|^2\). Las dos identidades inversas se verifican por coordenadas en sus dominios respectivos.

## Alcance geométrico
La métrica de referencia es ds²=e⁻ᵛdu²+dv²+Φ²e⁻ᵛdz², v=ln x, Φ=(1+√5)/2. f₀=141.7001 Hz y Ψ=0.999999 son parámetros de referencia. No se ha derivado γ de la métrica ni demostrado equivalencia unitaria con un operador geométrico autónomo.
