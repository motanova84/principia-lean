import Mathlib
/-! Autor: José Manuel Mota Burruezo. Variante propuesta en conversación, comentarios abreviados. No compilada. -/
noncomputable section
namespace QCAL.EnergiaArchimedeana
def amplitud (v : ℝ) : ℝ := Real.exp (-v / 2)
def nucleoContinuo (v : ℝ) : ℝ := amplitud v / (1 - Real.exp (-2 * v))
theorem denominador_pos (v : ℝ) (hv : 0 < v) : 0 < 1 - Real.exp (-2 * v) := by
  have he : Real.exp (-2 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith
theorem nucleoContinuo_pos (v : ℝ) (hv : 0 < v) : 0 < nucleoContinuo v := by
  unfold nucleoContinuo amplitud
  exact div_pos (Real.exp_pos _) (denominador_pos v hv)
theorem factorizacion_exacta (v : ℝ) (hv : 0 < v) :
    nucleoContinuo v * (1 - Real.exp (-2 * v)) = amplitud v := by
  unfold nucleoContinuo
  field_simp [ne_of_gt (denominador_pos v hv)]
theorem amplitud_le_nucleo (v : ℝ) (hv : 0 < v) : amplitud v ≤ nucleoContinuo v := by
  unfold nucleoContinuo
  apply (le_div_iff₀ (denominador_pos v hv)).mpr
  have ha : 0 ≤ amplitud v := by
    unfold amplitud
    positivity
  have hd : 1 - Real.exp (-2 * v) ≤ 1 := by linarith [Real.exp_pos (-2 * v)]
  calc
    amplitud v * (1 - Real.exp (-2 * v)) ≤ amplitud v * 1 :=
      mul_le_mul_of_nonneg_left hd ha
    _ = amplitud v := mul_one _
theorem interferencia_nonneg (θ : ℝ) : 0 ≤ 1 - Real.cos θ := by
  linarith [Real.cos_le_one θ]
theorem energia_continua_nonneg (v γ : ℝ) (hv : 0 < v) :
    0 ≤ nucleoContinuo v * (1 - Real.cos (γ * v)) := by
  exact mul_nonneg (nucleoContinuo_pos v hv).le (interferencia_nonneg (γ * v))
def funcionalRelacional (polar diagonal continua prima : ℝ) : ℝ :=
  polar + diagonal + continua - prima
theorem equilibrio_iff (polar diagonal continua prima : ℝ) :
    0 ≤ funcionalRelacional polar diagonal continua prima ↔
      prima ≤ polar + diagonal + continua := by
  unfold funcionalRelacional
  constructor <;> intro h <;> linarith
#print axioms denominador_pos
#print axioms nucleoContinuo_pos
#print axioms factorizacion_exacta
#print axioms amplitud_le_nucleo
#print axioms interferencia_nonneg
#print axioms energia_continua_nonneg
#print axioms equilibrio_iff
end QCAL.EnergiaArchimedeana
