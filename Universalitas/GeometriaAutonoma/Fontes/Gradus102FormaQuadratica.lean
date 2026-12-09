import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial algebraica; no compilada. No constituye formalización de clausurabilidad ni del espectro esencial. -/
noncomputable section
namespace QCAL.FormaQuadraticaArchive
def density (p v : ℝ) (a b c : ℂ) : ℝ :=
  Real.exp v * ‖a‖^2 + ‖b‖^2 + p⁻¹^2 * Real.exp v * ‖c‖^2
theorem density_nonneg (p v : ℝ) (a b c : ℂ) : 0 ≤ density p v a b c := by
  unfold density
  positivity
theorem density_zero_iff (p v : ℝ) (hp : p ≠ 0) (a b c : ℂ) :
    density p v a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have hu : 0 < Real.exp v := Real.exp_pos _
    have hz : 0 < p⁻¹^2 * Real.exp v := by
      exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hp)) hu
    have ha := mul_nonneg hu.le (sq_nonneg ‖a‖)
    have hb := sq_nonneg ‖b‖
    have hc := mul_nonneg hz.le (sq_nonneg ‖c‖)
    unfold density at h
    have h1 : Real.exp v * ‖a‖^2 = 0 := by linarith
    have h2 : ‖b‖^2 = 0 := by linarith
    have h3 : (p⁻¹^2 * Real.exp v) * ‖c‖^2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hu.ne')),
      norm_eq_zero.mp (sq_eq_zero_iff.mp h2),
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left hz.ne'))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [density]
#print axioms density_nonneg
#print axioms density_zero_iff
end QCAL.FormaQuadraticaArchive
