import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente aportada; comentarios abreviados y espacios normalizados. Candidato no compilado. Numeración del autor, distinta de algunas ampliaciones analíticas. -/
noncomputable section
namespace QCAL.ResolucionCanalCeroCeroGarganta
open Real
def gammaCanalCero (L : ℝ) (k : ℕ) : ℝ :=
  (((2 * k + 1 : ℕ) : ℝ) * Real.pi) / (2 * L)
def autovalorCanalCero (γ : ℝ) : ℝ := 1 / 4 + γ ^ 2
theorem cuantizacion_canal_cero_cero (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Real.cos (gammaCanalCero L k * L) = 0 ∧
    (1 / 4 : ℝ) < autovalorCanalCero (gammaCanalCero L k) := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h2L_ne : (2 : ℝ) * L ≠ 0 := mul_ne_zero two_ne_zero hL_ne
  have h_arg : gammaCanalCero L k * L = Real.pi / 2 + (k : ℝ) * Real.pi := by
    unfold gammaCanalCero
    have h_nat : (((2 * k + 1 : ℕ) : ℝ)) = (2 : ℝ) * (k : ℝ) + 1 := by
      push_cast
      ring
    rw [h_nat]
    field_simp [h2L_ne]
    ring
  have hγ_pos : 0 < gammaCanalCero L k := by
    unfold gammaCanalCero
    have hk_pos : (0 : ℝ) < (((2 * k + 1 : ℕ) : ℝ)) := by positivity
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h2L_pos : (0 : ℝ) < 2 * L := mul_pos two_pos hL
    positivity
  refine ⟨?_, ?_⟩
  · rw [h_arg, Real.cos_pi_div_two_add_nat_mul_pi]
  · unfold autovalorCanalCero
    have hsq_pos : 0 < (gammaCanalCero L k) ^ 2 := sq_pos_of_pos hγ_pos
    linarith
theorem autovalorCanalCero_estrictamente_creciente (L : ℝ) (hL : 0 < L) :
    StrictMono (fun k : ℕ => autovalorCanalCero (gammaCanalCero L k)) := by
  intro j k hjk
  have h_alt_lt : gammaCanalCero L j < gammaCanalCero L k := by
    unfold gammaCanalCero
    have h2L_pos : (0 : ℝ) < 2 * L := mul_pos two_pos hL
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hj_lt_k : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    have h_num_lt : (((2 * j + 1 : ℕ) : ℝ) * Real.pi) < (((2 * k + 1 : ℕ) : ℝ) * Real.pi) := by
      have hj_cast : (((2 * j + 1 : ℕ) : ℝ)) = 2 * (j : ℝ) + 1 := by push_cast; ring
      have hk_cast : (((2 * k + 1 : ℕ) : ℝ)) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hj_cast, hk_cast]
      nlinarith
    exact div_lt_div_of_pos_right h_num_lt h2L_pos
  have hj_pos : 0 < gammaCanalCero L j := by
    unfold gammaCanalCero
    have hk_pos : (0 : ℝ) < (((2 * j + 1 : ℕ) : ℝ)) := by positivity
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2L_pos : (0 : ℝ) < 2 * L := mul_pos two_pos hL
    positivity
  have h_sq_lt : (gammaCanalCero L j) ^ 2 < (gammaCanalCero L k) ^ 2 := by nlinarith
  unfold autovalorCanalCero
  linarith
#print axioms cuantizacion_canal_cero_cero
#print axioms autovalorCanalCero_estrictamente_creciente
end QCAL.ResolucionCanalCeroCeroGarganta
