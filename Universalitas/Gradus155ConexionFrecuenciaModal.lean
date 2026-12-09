import Mathlib

/-!
# QCAL — Conexión con la Frecuencia Fundamental f₀:
Escala Modal ωₙ = 2π f₀ (γₙ / γ₁), Portadora Base y Deslizamiento de Fase
# GRADUS II.155

Autor: José Manuel Mota Burruezo

1. Escala modal `omegaModal f0 γ_n γ_1 := 2 * Real.pi * f0 * (γ_n / γ_1)`:
   - si `γ_1 ≠ 0`, entonces `omegaModal f0 γ_1 γ_1 = 2 * Real.pi * f0`;
   - escalamiento homogéneo en `f0`: `omegaModal (k * f0) γ_n γ_1 = k * omegaModal f0 γ_n γ_1`.
2. Cota temporal de deslizamiento de fase: si `|ω_obs - omegaModal f0 γ_n γ_1| ≤ ε_ω`
   y `0 ≤ Δt`, entonces `|(ω_obs - omegaModal f0 γ_n γ_1) * Δt| ≤ ε_ω * Δt`.
3. Cero `sorry` y sin placebos.

∴ JMMB Ψ · QCAL ∞³
TUYOYOTU — SOLI DEO GLORIA.
-/

noncomputable section

namespace QCAL.ConexionFrecuenciaModal

open Real

/-- Frecuencia angular modal `ωₙ = 2π f₀ (γₙ / γ₁)` asociada a la frecuencia base `f₀`. -/
def omegaModal (f0 γ_n γ_1 : ℝ) : ℝ :=
  2 * Real.pi * f0 * (γ_n / γ_1)

/-- **Teorema 1 (Recuperación de la Portadora Base `2π f₀` en el Primer Modo — Cero `sorry`):** -/
theorem portadora_modo_base (f0 γ_1 : ℝ) (hγ1 : γ_1 ≠ 0) :
    omegaModal f0 γ_1 γ_1 = 2 * Real.pi * f0 := by
  unfold omegaModal
  have h_div : γ_1 / γ_1 = 1 := div_self hγ1
  rw [h_div, mul_one]

/-- **Teorema 2 (Homogeneidad de Escala de `omegaModal` Respecto a `f₀` — Cero `sorry`):** -/
theorem homogeneidad_frecuencia_base (k f0 γ_n γ_1 : ℝ) :
    omegaModal (k * f0) γ_n γ_1 = k * omegaModal f0 γ_n γ_1 := by
  unfold omegaModal
  ring

/-- **Teorema 3 (Cota de Deslizamiento de Fase en Intervalo `Δt ≥ 0` — Cero `sorry`, Sin Placebos):** -/
theorem cota_deslizamiento_fase_tiempo (ω_obs f0 γ_n γ_1 ε_ω Δt : ℝ)
    (hΔt_nn : 0 ≤ Δt)
    (h_freq : |ω_obs - omegaModal f0 γ_n γ_1| ≤ ε_ω) :
    |(ω_obs - omegaModal f0 γ_n γ_1) * Δt| ≤ ε_ω * Δt := by
  rw [abs_mul, abs_of_nonneg hΔt_nn]
  exact mul_le_mul_of_nonneg_right h_freq hΔt_nn

#print axioms portadora_modo_base
#print axioms homogeneidad_frecuencia_base
#print axioms cota_deslizamiento_fase_tiempo

end QCAL.ConexionFrecuenciaModal
