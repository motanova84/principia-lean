# GRADUS II.090 — ProjectioErgodica

JMMB · QCAL ∞³. Consolidación analítica reconstruida a partir de los desarrollos suministrados; Lean no certificado.

Para \(\gamma\ne0\), \(|s(T\gamma)|\le\min(1,1/(T|\gamma|))\to0\). Para gamma=0 el valor es uno.
Por dominación por \(w_k\), \(\lim_{T\to\infty} B_T(u)=\sum_{\gamma_k=0}|u_k|^2=\|Pu\|^2\), donde P es la proyección ortogonal sobre ker H.
Extensión vectorial: \(A_Tu=T^{-1}\int_0^T U(t)u\,dt\) (integral de Bochner, continuidad fuerte). Su multiplicador es \(m_T(\gamma)=1\) si gamma=0, y \((1-e^{-iT\gamma})/(iT\gamma)\) si gamma no es cero. Tiene módulo a lo sumo uno y tiende al indicador de gamma=0. Dominación por \(4|u_k|^2\) da \(\|A_Tu-Pu\|\to0\).
Si existe brecha \(\delta=\inf_{\gamma_k\ne0}|\gamma_k|>0\), \(\|A_T-P\|\le\min(1,2/(T\delta))\). Sin brecha y con alturas no nulas acumulándose en cero, \(\|A_T-P\|=1\) para todo T positivo. El candidato Lean original sólo desarrolla el modo escalar, no la proyección fuerte.

## Alcance
Métrica de referencia ds²=e⁻ᵛdu²+dv²+Φ²e⁻ᵛdz², v=ln x, Φ=(1+√5)/2; f₀=141.7001 Hz y Ψ=0.999999. No se deriva aquí gamma de esa métrica ni se demuestra una correspondencia aritmética independiente.
