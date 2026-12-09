import Mathlib
/- Autor: José Manuel Mota Burruezo. Fuente de conversación, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.ReduccionSchrodingerAutonoma
open Real
def potencialV (λ_u λ_z v : ℝ) : ℝ :=
  (1 / 4 : ℝ) + (λ_u + Real.goldenRatio⁻¹ ^ 2 * λ_z) * Real.exp v
theorem umbral_y_cota_potencialV (λ_u λ_z v : ℝ)
    (hλu : 0 ≤ λ_u) (hλz : 0 ≤ λ_z) :
    ((1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ)) ∧
    0 ≤ λ_u + Real.goldenRatio⁻¹ ^ 2 * λ_z ∧
    (1 / 4 : ℝ) ≤ potencialV λ_u λ_z v := by
  have h_sq : ((1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ)) := by norm_num
  have h_coeff : 0 ≤ λ_u + Real.goldenRatio⁻¹ ^ 2 * λ_z := by
    exact add_nonneg hλu (mul_nonneg (sq_nonneg _) hλz)
  have h_pot_ge : (1 / 4 : ℝ) ≤ potencialV λ_u λ_z v := by
    unfold potencialV
    exact le_add_of_nonneg_right (mul_nonneg h_coeff (Real.exp_pos v).le)
  exact ⟨h_sq, h_coeff, h_pot_ge⟩
theorem potencialV_mono (λ_u λ_z v₁ v₂ : ℝ)
    (hλu : 0 ≤ λ_u) (hλz : 0 ≤ λ_z) (hv : v₁ ≤ v₂) :
    potencialV λ_u λ_z v₁ ≤ potencialV λ_u λ_z v₂ := by
  unfold potencialV
  have h_coeff : 0 ≤ λ_u + Real.goldenRatio⁻¹ ^ 2 * λ_z := by
    exact add_nonneg hλu (mul_nonneg (sq_nonneg _) hλz)
  have hexp_le : Real.exp v₁ ≤ Real.exp v₂ := Real.exp_le_exp.mpr hv
  exact add_le_add_left (mul_le_mul_of_nonneg_left hexp_le h_coeff) _
#print axioms umbral_y_cota_potencialV
#print axioms potencialV_mono
end QCAL.ReduccionSchrodingerAutonoma
