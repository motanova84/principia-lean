import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente aportada; comentarios abreviados y espacios normalizados. Candidato no compilado. Numeración del autor, distinta de algunas ampliaciones analíticas. -/
noncomputable section
namespace QCAL.CanalRadialDistinguido
open Real
def acoplamientoModo (m n : ℤ) : ℝ :=
  (m : ℝ) ^ 2 + Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2
def potencialModo (m n : ℤ) (v : ℝ) : ℝ :=
  1 / 4 + acoplamientoModo m n * Real.exp v
theorem canal_distinguido_vs_modos_transversales (m n : ℤ) (v : ℝ) :
    potencialModo 0 0 v = (1 / 4 : ℝ) ∧
    ((m ≠ 0 ∨ n ≠ 0) → (1 / 4 : ℝ) < potencialModo m n v) := by
  refine ⟨?_, ?_⟩
  · unfold potencialModo acoplamientoModo
    simp
  · intro hmn
    unfold potencialModo acoplamientoModo
    have hphi_pos : 0 < Real.goldenRatio⁻¹ ^ 2 := by
      have h1 : 0 < Real.goldenRatio := Real.goldenRatio_pos
      positivity
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have hm_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hn_nn : 0 ≤ Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2 := by
      have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      exact mul_nonneg hphi_pos.le hn2
    have hA_pos : 0 < (m : ℝ) ^ 2 + Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2 := by
      rcases hmn with hm | hn
      · have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        have hm_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hm_ne
        linarith
      · have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hn_sq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero hn_ne
        have hn_pos : 0 < Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2 := mul_pos hphi_pos hn_sq_pos
        linarith
    have hprod_pos :
        0 < ((m : ℝ) ^ 2 + Real.goldenRatio⁻¹ ^ 2 * (n : ℝ) ^ 2) * Real.exp v :=
      mul_pos hA_pos hexp_pos
    linarith
theorem exceso_canal_distinguido (γ : ℝ) :
    ((1 / 4 : ℝ) + γ ^ 2) - potencialModo 0 0 0 = γ ^ 2 := by
  have h0 : potencialModo 0 0 0 = (1 / 4 : ℝ) := (canal_distinguido_vs_modos_transversales 0 0 0).1
  rw [h0]
  ring
#print axioms canal_distinguido_vs_modos_transversales
#print axioms exceso_canal_distinguido
end QCAL.CanalRadialDistinguido
