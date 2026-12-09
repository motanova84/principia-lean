import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente aportada; comentarios abreviados y espacios normalizados. Candidato no compilado. Numeración del autor, distinta de algunas ampliaciones analíticas. -/
noncomputable section
namespace QCAL.CanalToroidalCeroCero
open Real
def acoplamientoToroidal (m n : ℤ) : ℝ :=
  (m : ℝ) ^ 2 + Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2
def potencialCanal (m n : ℤ) (v : ℝ) : ℝ :=
  1 / 4 + acoplamientoToroidal m n * Real.exp v
theorem acoplamientoToroidal_nonneg_y_cero_iff (m n : ℤ) :
    0 ≤ acoplamientoToroidal m n ∧
    (acoplamientoToroidal m n = 0 ↔ m = 0 ∧ n = 0) := by
  have hphi_pos : 0 < Real.goldenRatio⁻¹ ^ 2 := by
    have h1 : 0 < Real.goldenRatio := Real.goldenRatio_pos
    positivity
  have hm_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have hn_nn : 0 ≤ Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2 := by
    have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    exact mul_nonneg hphi_pos.le hn2
  refine ⟨by unfold acoplamientoToroidal; linarith, ?_⟩
  constructor
  · intro h0
    unfold acoplamientoToroidal at h0
    have hm0 : (m : ℝ) ^ 2 = 0 := by linarith
    have hn_term0 : Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2 = 0 := by linarith
    have hm_real : (m : ℝ) = 0 := sq_eq_zero_iff.mp hm0
    have hn_sq : (n : ℝ) ^ 2 = 0 := (mul_eq_zero.mp hn_term0).resolve_left (ne_of_gt hphi_pos)
    have hn_real : (n : ℝ) = 0 := sq_eq_zero_iff.mp hn_sq
    exact ⟨Int.cast_eq_zero.mp hm_real, Int.cast_eq_zero.mp hn_real⟩
  · rintro ⟨rfl, rfl⟩
    unfold acoplamientoToroidal
    simp
theorem canal_cero_cero_y_canales_confinantes (m n : ℤ) (v : ℝ) :
    potencialCanal 0 0 v = (1 / 4 : ℝ) ∧
    ((m ≠ 0 ∨ n ≠ 0) → (1 / 4 : ℝ) < potencialCanal m n v) := by
  refine ⟨?_, ?_⟩
  · unfold potencialCanal
    have h0 : acoplamientoToroidal 0 0 = 0 :=
      (acoplamientoToroidal_nonneg_y_cero_iff 0 0).2.mpr ⟨rfl, rfl⟩
    rw [h0, zero_mul, add_zero]
  · intro hmn
    unfold potencialCanal
    have h_not_zero : ¬ (m = 0 ∧ n = 0) := by
      rintro ⟨hm, hn⟩
      rcases hmn with h1 | h2
      · exact h1 hm
      · exact h2 hn
    have hA_ne : acoplamientoToroidal m n ≠ 0 := by
      intro hA0
      exact h_not_zero ((acoplamientoToroidal_nonneg_y_cero_iff m n).2.mp hA0)
    have hA_nn : 0 ≤ acoplamientoToroidal m n :=
      (acoplamientoToroidal_nonneg_y_cero_iff m n).1
    have hA_pos : 0 < acoplamientoToroidal m n := lt_of_le_of_ne hA_nn hA_ne.symm
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have hprod_pos : 0 < acoplamientoToroidal m n * Real.exp v := mul_pos hA_pos hexp_pos
    linarith
#print axioms acoplamientoToroidal_nonneg_y_cero_iff
#print axioms canal_cero_cero_y_canales_confinantes
end QCAL.CanalToroidalCeroCero
