import Mathlib
/-! Autor: José Manuel Mota Burruezo. II.116–117.
Núcleo algebraico de la comparación de densidades. Compilación pendiente.
No formaliza la ley de Weyl ni la fórmula de Riemann–von Mangoldt. -/
noncomputable section
namespace QCAL.LexNumerationisSpectralis

def altura (L : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1 / 2) * Real.pi / L

theorem altura_le_iff (L T : ℝ) (hL : 0 < L) (k : ℕ) :
    altura L k ≤ T ↔ (k : ℝ) + 1 / 2 ≤ L * T / Real.pi := by
  unfold altura
  rw [div_le_iff₀ hL, le_div_iff₀ Real.pi_pos]
  rw [mul_comm T L]

def coefExponencial (b : ℝ) : ℝ := 2 / (b * Real.pi)
def coefRiemann : ℝ := 1 / (2 * Real.pi)

theorem discrepancia_cuadruple :
    coefExponencial 1 = 4 * coefRiemann := by
  unfold coefExponencial coefRiemann
  field_simp [ne_of_gt Real.pi_pos] <;> ring

theorem coincidencia_coef_iff (b : ℝ) (hb : 0 < b) :
    coefExponencial b = coefRiemann ↔ b = 4 := by
  unfold coefExponencial coefRiemann
  constructor
  · intro h
    have hh := (div_eq_div_iff (mul_ne_zero (ne_of_gt hb) (ne_of_gt Real.pi_pos))
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt Real.pi_pos))).mp h
    have he : (b - 4) * Real.pi = 0 := by linarith
    have hz := (mul_eq_zero.mp he).resolve_right (ne_of_gt Real.pi_pos)
    linarith
  · rintro rfl
    field_simp [ne_of_gt Real.pi_pos] <;> ring

#print axioms altura_le_iff
#print axioms discrepancia_cuadruple
#print axioms coincidencia_coef_iff
end QCAL.LexNumerationisSpectralis
