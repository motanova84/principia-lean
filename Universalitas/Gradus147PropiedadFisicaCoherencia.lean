import Mathlib

/-! GRADUS II.147 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente.
Identidades matemáticas, no validación empírica del campo. -/

noncomputable section

namespace QCAL.PropiedadFisicaCoherencia

open Real

theorem norma_unitaria_fase_armonica (ω t : ℝ) :
    ‖Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I (ω * t)

theorem superposicion_fases_conjugadas (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp ((-(φ : ℂ)) * Complex.I) =
      (((2 * Real.cos φ : ℝ) : ℂ)) := by
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem contraccion_compuesta_dos_etapas (E₀ E₁ E₂ α₁ α₂ : ℝ)
    (hα₂_nn : 0 ≤ α₂)
    (h1 : E₁ ≤ α₁ * E₀)
    (h2 : E₂ ≤ α₂ * E₁) :
    E₂ ≤ (α₂ * α₁) * E₀ := by
  calc
    E₂ ≤ α₂ * E₁ := h2
    _ ≤ α₂ * (α₁ * E₀) := mul_le_mul_of_nonneg_left h1 hα₂_nn
    _ = (α₂ * α₁) * E₀ := by ring

#print axioms norma_unitaria_fase_armonica
#print axioms superposicion_fases_conjugadas
#print axioms contraccion_compuesta_dos_etapas

end QCAL.PropiedadFisicaCoherencia
