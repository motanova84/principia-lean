import Mathlib
namespace QCAL.AsymptoticDensityThreshold

noncomputable def threshold (C : ℝ) : ℝ :=
  2 * Real.pi * Real.exp (2 * Real.pi * C)

noncomputable def background (T : ℝ) : ℝ :=
  Real.log (|T| / (2 * Real.pi)) / (2 * Real.pi)

theorem threshold_pos (C : ℝ) : 0 < threshold C := by
  unfold threshold
  positivity

theorem asymptotic_domination (C T : ℝ)
    (h : threshold C ≤ |T|) : C ≤ background T := by
  have hp : 0 < 2 * Real.pi := by positivity
  have he : Real.exp (2 * Real.pi * C) ≤ |T| / (2 * Real.pi) := by
    apply (le_div_iff₀ hp).2
    simpa [threshold, mul_comm] using h
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  unfold background
  apply (le_div_iff₀ hp).2
  simpa [mul_comm] using hl

theorem eventual_positivity (C T fluct : ℝ)
    (hT : threshold C ≤ |T|)
    (hf : -C ≤ fluct) : 0 ≤ background T + fluct := by
  linarith [asymptotic_domination C T hT]

theorem weighted_positivity_iff (r : ℝ) :
    (∀ w : ℝ, 0 ≤ w → 0 ≤ r * w) ↔ 0 ≤ r := by
  constructor
  · intro h
    simpa using h 1 zero_le_one
  · intro h w hw
    exact mul_nonneg h hw

theorem patch_conditional (r : ℝ → ℝ) (C : ℝ)
    (hout : ∀ t, threshold C ≤ |t| → 0 ≤ r t)
    (hin : ∀ t, |t| < threshold C → 0 ≤ r t) :
    ∀ t, 0 ≤ r t := by
  intro t
  rcases le_or_gt (threshold C) |t| with h | h
  · exact hout t h
  · exact hin t h

#print axioms threshold_pos
#print axioms asymptotic_domination
#print axioms eventual_positivity
#print axioms weighted_positivity_iff
#print axioms patch_conditional
end QCAL.AsymptoticDensityThreshold
