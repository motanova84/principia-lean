# GRADUS II.093 — CommutatioIntegralis

JMMB · QCAL ∞³. Reconstrucción analítica de la fuente suministrada; Lean no certificado.

Definir \(F(t)=\Re\langle u,U(t)u\rangle=\sum_k\cos(t\gamma_k)w_k\). La serie converge uniformemente en toda la recta por Weierstrass, pues cada módulo está acotado por w_k. Por tanto F es continua y cada suma finita es integrable. Para cualquier T real, usando integrales orientadas, \(\left|\int_0^T(F(t)-\sum_{k<N}\cos(t\gamma_k)w_k)\,dt\right|\le |T|r_N\to0\). Por linealidad de la integral finita y paso al límite, \(\int_0^T F(t)\,dt=\sum_k w_k\int_0^T\cos(t\gamma_k)\,dt\). La serie de integrales converge absolutamente por la cota |T|w_k. Revisar orientación de tsum_eq y reescritura de HasSum en los candidatos originales; no se certifica la API intervalIntegral.hasSum_integral.

Referencias del modelo: f₀=141.7001 Hz, Ψ=0.999999, Φ=(1+√5)/2; ds²=e⁻ᵛdu²+dv²+Φ²e⁻ᵛdz². No se deriva el operador diagonal de la métrica.
