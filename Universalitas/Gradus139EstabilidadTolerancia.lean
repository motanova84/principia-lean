import Mathlib
/-! GRADUS II.139 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente.
Las cotas de autovalores son hipótesis en los dos últimos teoremas. -/
noncomputable section
namespace QCAL.EstabilidadToleranciaEspectral
open Real
theorem norm_sq_exp_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  have h_re : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have h_im : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h_re, h_im]
  have h_pyth := Real.sin_sq_add_cos_sq θ
  nlinarith
theorem cota_desviacion_arista_por_coherencia (θ Ψ : ℝ)
    (h_coh : Ψ ≤ (1 + Real.cos θ) / 2) :
    1 - Real.cos θ ≤ 2 * (1 - Ψ) ∧
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 4 * (1 - Ψ) := by
  have h_cos : 1 - Real.cos θ ≤ 2 * (1 - Ψ) := by
    linarith
  refine ⟨h_cos, ?_⟩
  rw [norm_sq_exp_sub_one θ]
  linarith
theorem brecha_espectral_residual (λ₀ λ₁ ε₀ ε₁ : ℝ)
    (h_mar : λ₀ ≤ ε₀)
    (h_ola : 7 - ε₁ ≤ λ₁) :
    7 - (ε₀ + ε₁) ≤ λ₁ - λ₀ := by
  linarith
theorem brecha_espectral_estricta_pos (λ₀ λ₁ ε₀ ε₁ : ℝ)
    (h_mar : λ₀ ≤ ε₀)
    (h_ola : 7 - ε₁ ≤ λ₁)
    (h_umbral : ε₀ + ε₁ < 7) :
    0 < λ₁ - λ₀ := by
  have h_gap := brecha_espectral_residual λ₀ λ₁ ε₀ ε₁ h_mar h_ola
  linarith
#print axioms norm_sq_exp_sub_one
#print axioms cota_desviacion_arista_por_coherencia
#print axioms brecha_espectral_residual
#print axioms brecha_espectral_estricta_pos
end QCAL.EstabilidadToleranciaEspectral
