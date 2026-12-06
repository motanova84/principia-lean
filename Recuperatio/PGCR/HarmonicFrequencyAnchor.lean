import Mathlib
open BigOperators Real
namespace QCAL_HarmonicAnchor

/-! PGCR v3.1 mathematical model; candidate pending Lean verification. -/
def f0_rat : ℚ := 1417001 / 10000
def b_star (p : Fin 15) : ℚ := if p = 0 then 2 else -(1 / 14)
def b_tilde (p : Fin 15) : ℚ := b_star p - 1 / 15

theorem sum_b_tilde_eq_zero : (∑ p : Fin 15, b_tilde p) = 0 := by decide

def modalFreq (p : Fin 15) : ℚ := f0_rat * (1 + b_tilde p / 7)

theorem sum_modal_frequencies_exact :
    (∑ p : Fin 15, modalFreq p) = 15 * f0_rat := by decide

def deltaFreq (p : Fin 15) : ℚ := modalFreq p - f0_rat

theorem sum_delta_frequencies_eq_zero :
    (∑ p : Fin 15, deltaFreq p) = 0 := by decide

theorem longitudinal_exact : modalFreq 0 = f0_rat * (134 / 105) := by decide
theorem transverse_exact (p : Fin 15) (hp : p ≠ 0) :
    modalFreq p = f0_rat * (1441 / 1470) := by
  simp [modalFreq, b_tilde, b_star, hp] <;> ring

def relativePeriod : ℚ := 1470 / (29 * f0_rat)
theorem relative_period_longitudinal : deltaFreq 0 * relativePeriod = 14 := by decide
theorem relative_period_transverse (p : Fin 15) (hp : p ≠ 0) :
    deltaFreq p * relativePeriod = -1 := by
  rw [deltaFreq, transverse_exact p hp]
  norm_num [relativePeriod, f0_rat]

noncomputable def psiOrient (t : ℝ) (v : Fin 15 → ℚ) : ℝ :=
  (1 / 15) * ∑ p : Fin 15,
    (Real.cos (Real.pi * ((deltaFreq p : ℝ) * t + (v p : ℝ) / 7))) ^ 2

theorem psiOrient_bounds (t : ℝ) (v : Fin 15 → ℚ) :
    0 ≤ psiOrient t v ∧ psiOrient t v ≤ 1 := by
  unfold psiOrient
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have h_le : ∑ p : Fin 15,
        (Real.cos (Real.pi * ((deltaFreq p : ℝ) * t + (v p : ℝ) / 7))) ^ 2 ≤ 15 := by
      calc
        _ ≤ ∑ _p : Fin 15, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi * ((deltaFreq p : ℝ) * t + (v p : ℝ) / 7)),
            sq_nonneg (Real.sin (Real.pi * ((deltaFreq p : ℝ) * t + (v p : ℝ) / 7)))]
        _ = 15 := by simp
    linarith

theorem psiOrient_initial_alignment :
    psiOrient 0 (fun _ => 0) = 1 := by
  norm_num [psiOrient]

#print axioms sum_b_tilde_eq_zero
#print axioms sum_modal_frequencies_exact
#print axioms sum_delta_frequencies_eq_zero
#print axioms longitudinal_exact
#print axioms transverse_exact
#print axioms relative_period_longitudinal
#print axioms relative_period_transverse
#print axioms psiOrient_bounds
#print axioms psiOrient_initial_alignment
end QCAL_HarmonicAnchor
