import Mathlib
/- Autor: José Manuel Mota Burruezo. Fuente de conversación, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.SucesionAlturasGarganta
open Real
def alturaGarganta (L : ℝ) (k : ℕ) : ℝ :=
  (((2 * k + 1 : ℕ) : ℝ) * Real.pi) / (2 * L)
def autovalorGarganta (γ : ℝ) : ℝ := 1 / 4 + γ ^ 2
theorem alturaGarganta_anula_cos_y_pos (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Real.cos (alturaGarganta L k * L) = 0 ∧
    0 < alturaGarganta L k := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h2L_ne : (2 : ℝ) * L ≠ 0 := mul_ne_zero two_ne_zero hL_ne
  have h_arg2 : alturaGarganta L k * L =
      Real.pi / 2 + (k : ℝ) * Real.pi := by
    unfold alturaGarganta
    have h_nat : (((2 * k + 1 : ℕ) : ℝ)) = (2 : ℝ) * (k : ℝ) + 1 := by
      push_cast
      ring
    rw [h_nat]
    field_simp [h2L_ne]
    ring
  refine ⟨?_, ?_⟩
  · rw [h_arg2, Real.cos_pi_div_two_add_nat_mul_pi]
  · unfold alturaGarganta
    have hk_pos : (0 : ℝ) < (((2 * k + 1 : ℕ) : ℝ)) := by positivity
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2L_pos : (0 : ℝ) < 2 * L := mul_pos two_pos hL
    positivity
theorem autovalorGarganta_estrictamente_creciente (L : ℝ) (hL : 0 < L) :
    StrictMono (fun k : ℕ => autovalorGarganta (alturaGarganta L k)) := by
  intro j k hjk
  have hj_lt_k : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  have h_alt_lt : alturaGarganta L j < alturaGarganta L k := by
    unfold alturaGarganta
    have h2L_pos : (0 : ℝ) < 2 * L := mul_pos two_pos hL
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h_num_lt : (((2 * j + 1 : ℕ) : ℝ) * Real.pi) < (((2 * k + 1 : ℕ) : ℝ) * Real.pi) := by
      have hj_cast : (((2 * j + 1 : ℕ) : ℝ)) = 2 * (j : ℝ) + 1 := by push_cast; ring
      have hk_cast : (((2 * k + 1 : ℕ) : ℝ)) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hj_cast, hk_cast]
      nlinarith
    exact div_lt_div_of_pos_right h_num_lt h2L_pos
  have hj_pos : 0 < alturaGarganta L j := (alturaGarganta_anula_cos_y_pos L hL j).2
  have h_sq_lt : (alturaGarganta L j) ^ 2 < (alturaGarganta L k) ^ 2 := by
    nlinarith
  unfold autovalorGarganta
  linarith
#print axioms alturaGarganta_anula_cos_y_pos
#print axioms autovalorGarganta_estrictamente_creciente
end QCAL.SucesionAlturasGarganta
