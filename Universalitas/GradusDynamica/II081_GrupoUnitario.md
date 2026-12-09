# GRADUS II.081 — GrupoUnitario

José Manuel Mota Burruezo · QCAL ∞³

Estado: argumento analítico para el modelo diagonal; formalización Lean pendiente de certificación.

Sea \(p_k(t)=e^{-it\gamma_k}\) y \(U(t)u=(p_k(t)u_k)_k\). Como \(|p_k(t)|=1\), el operador es lineal, preserva norma y producto interno. \(p_k(0)=1\), \(p_k(t+s)=p_k(t)p_k(s)\), \(p_k(-t)=\bar p_k(t)\); por tanto \(U(0)=I,\ U(t+s)=U(t)U(s),\ U(-t)=U(t)^*\).
Para continuidad fuerte, cada sumando de \(\|U(t)u-U(t_0)u\|^2\) tiende a cero y está dominado por \(4|u_k|^2\). Convergencia dominada prueba el resultado.
Además \(\gamma U(t)u=U(t)\gamma u\), de donde invariancia del dominio y conmutación con H. La norma gráfica se conserva. Esto no implica conservación de energía de un fluido no lineal.

## Alcance geométrico
La métrica de referencia es ds²=e⁻ᵛdu²+dv²+Φ²e⁻ᵛdz², v=ln x, Φ=(1+√5)/2. f₀=141.7001 Hz y Ψ=0.999999 son parámetros de referencia. No se ha derivado γ de la métrica ni demostrado equivalencia unitaria con un operador geométrico autónomo.
