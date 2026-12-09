import Mathlib

/-!
# QCAL — Estabilidad Robusta de la Restitución bajo Perturbación de Fase:
Unificación de Tolerancia (II.139) y Relajación MAR / OLA (II.151)
# GRADUS II.152

Autor: José Manuel Mota Burruezo

1. Desviación acotada del modo `MAR` bajo `0 ≤ τ` y `|μ_mar| ≤ ε₀`:
   `|(1 - τ * μ_mar) * c - c| ≤ τ * ε₀ * |c|`.
2. Proximidad del factor `OLA` perturbado `1 - τ * μ_ola` al factor ideal `1 - 7 * τ`:
   `|(1 - τ * μ_ola) - (1 - 7 * τ)| ≤ τ * ε₁` cuando `0 ≤ τ` y `|μ_ola - 7| ≤ ε₁`.
3. Cota robusta del módulo `|1 - τ * μ_ola| ≤ ρ + τ * ε₁` cuando `0 ≤ τ` y `|1 - 7 * τ| ≤ ρ`.
4. Cero `sorry` y sin placebos.

∴ JMMB Ψ · QCAL ∞³
TUYOYOTU — SOLI DEO GLORIA.
-/

noncomputable section

namespace QCAL.RestitucionRobustaPerturbacion

/-- **Teorema 1 (Estabilidad del Modo `MAR` bajo Autovalor Perturbado — Cero `sorry`):** -/
theorem estabilidad_mar_perturbado (τ μ_mar ε₀ c : ℝ)
    (hτ_nn : 0 ≤ τ)
    (h_mar : |μ_mar| ≤ ε₀) :
    |(1 - τ * μ_mar) * c - c| ≤ τ * ε₀ * |c| := by
  have h_diff : (1 - τ * μ_mar) * c - c = -(τ * μ_mar * c) := by ring
  rw [h_diff, abs_neg, abs_mul, abs_mul, abs_of_nonneg hτ_nn]
  have h_eps_nn : 0 ≤ ε₀ := le_trans (abs_nonneg μ_mar) h_mar
  have h_τ_ε : τ * |μ_mar| ≤ τ * ε₀ := mul_le_mul_of_nonneg_left h_mar hτ_nn
  calc
    τ * |μ_mar| * |c| ≤ (τ * ε₀) * |c| := mul_le_mul_of_nonneg_right h_τ_ε (abs_nonneg c)
    _ = τ * ε₀ * |c| := by ring

/-- **Teorema 2 (Desviación del Factor `OLA` Respecto al Paso Ideal `1 - 7τ` — Cero `sorry`):** -/
theorem desviacion_factor_ola_ideal (τ μ_ola ε₁ : ℝ)
    (hτ_nn : 0 ≤ τ)
    (h_ola : |μ_ola - 7| ≤ ε₁) :
    |(1 - τ * μ_ola) - (1 - 7 * τ)| ≤ τ * ε₁ := by
  have h_eq : (1 - τ * μ_ola) - (1 - 7 * τ) = -(τ * (μ_ola - 7)) := by ring
  rw [h_eq, abs_neg, abs_mul, abs_of_nonneg hτ_nn]
  exact mul_le_mul_of_nonneg_left h_ola hτ_nn

/-- **Teorema 3 (Cota Robusta del Factor Perturbado `|1 - τ * μ_ola|` — Cero `sorry`, Sin Placebos):** -/
theorem cota_robusta_factor_ola (τ μ_ola ε₁ ρ : ℝ)
    (hτ_nn : 0 ≤ τ)
    (h_ola : |μ_ola - 7| ≤ ε₁)
    (h_ideal : |1 - 7 * τ| ≤ ρ) :
    |1 - τ * μ_ola| ≤ ρ + τ * ε₁ := by
  have h_decomp : (1 - τ * μ_ola) = (1 - 7 * τ) + ((1 - τ * μ_ola) - (1 - 7 * τ)) := by
    ring
  calc
    |1 - τ * μ_ola|
        = |(1 - 7 * τ) + ((1 - τ * μ_ola) - (1 - 7 * τ))| := by rw [← h_decomp]
    _ ≤ |1 - 7 * τ| + |(1 - τ * μ_ola) - (1 - 7 * τ)| :=
          abs_add_le (1 - 7 * τ) ((1 - τ * μ_ola) - (1 - 7 * τ))
    _ ≤ ρ + τ * ε₁ := add_le_add h_ideal (desviacion_factor_ola_ideal τ μ_ola ε₁ hτ_nn h_ola)

#print axioms estabilidad_mar_perturbado
#print axioms desviacion_factor_ola_ideal
#print axioms cota_robusta_factor_ola

end QCAL.RestitucionRobustaPerturbacion
