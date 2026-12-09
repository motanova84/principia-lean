import Mathlib
/-! Autor: José Manuel Mota Burruezo. Variante propuesta en conversación, comentarios abreviados. No compilada. -/
noncomputable section
namespace QCAL.PositivitasLucis
open BigOperators
def energia (z : ℂ) : ℝ := ‖z‖ ^ 2
def energiaRed {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a : ι → ℂ) : ℝ :=
  ∑ k ∈ S, w k * energia (a k)
theorem energia_nonneg (z : ℂ) : 0 ≤ energia z := by
  unfold energia
  positivity
theorem energia_zero_iff (z : ℂ) : energia z = 0 ↔ z = 0 := by
  unfold energia
  constructor
  · intro h
    have hn : ‖z‖ = 0 := by nlinarith
    exact norm_eq_zero.mp hn
  · rintro rfl
    simp
theorem energiaRed_nonneg {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a : ι → ℂ)
    (hw : ∀ k ∈ S, 0 ≤ w k) : 0 ≤ energiaRed S w a := by
  unfold energiaRed
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (hw k hk) (energia_nonneg (a k))
theorem interferencia_dominada (z w : ℂ) :
    2 * ‖z * w‖ ≤ energia z + energia w := by
  unfold energia
  rw [norm_mul]
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
theorem energia_dual (z : ℂ) : energia (starRingEnd ℂ z) = energia z := by
  unfold energia
  simp
theorem recorrido_acotado (ell γ : ℝ) (hell : 0 ≤ ell) :
    |ell * Real.exp (-ell / 2) * Real.cos (γ * ell)| ≤ ell * Real.exp (-ell / 2) := by
  have hw : 0 ≤ ell * Real.exp (-ell / 2) := mul_nonneg hell (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ (ell * Real.exp (-ell / 2)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hw
    _ = _ := mul_one _
#print axioms energia_nonneg
#print axioms energia_zero_iff
#print axioms energiaRed_nonneg
#print axioms interferencia_dominada
#print axioms energia_dual
#print axioms recorrido_acotado
end QCAL.PositivitasLucis
