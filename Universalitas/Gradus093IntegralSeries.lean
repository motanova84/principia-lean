import Mathlib
/-! JMMB — II.093. Reconstructed candidate, compilation pending.
The integration interchange API must be checked against the pinned Mathlib.
-/
noncomputable section
namespace QCAL.Gradus093
open MeasureTheory intervalIntegral BigOperators

def correlationReal (g w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k, Real.cos (t * g k) * w k

theorem term_bound (g w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (t : ℝ) (k : ℕ) :
    ‖Real.cos (t*g k)*w k‖ ≤ w k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
  simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (t*g k)) (hw k)

theorem term_summable (g w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : Summable w) (t : ℝ) :
    Summable (fun k => Real.cos (t*g k)*w k) :=
  Summable.of_norm_bounded hs (term_bound g w hw t)

theorem integral_series (g w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : Summable w) (T : ℝ) :
    (∫ t in (0:ℝ)..T, correlationReal g w t) =
      ∑' k, (∫ t in (0:ℝ)..T, Real.cos (t*g k)) * w k := by
  have hi : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => Real.cos (t*g k)*w k) volume 0 T := by
    intro k
    exact ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul_const _).intervalIntegrable 0 T
  have hc : IntervalIntegrable (fun _ : ℝ => ∑' k, w k) volume 0 T := intervalIntegrable_const
  have hb : ∀ t ∈ Set.uIcc (0:ℝ) T, ∀ k : ℕ, ‖Real.cos (t*g k)*w k‖ ≤ w k := by
    intro t _ k
    exact term_bound g w hw t k
  have hh : ∀ t ∈ Set.uIcc (0:ℝ) T,
      HasSum (fun k => Real.cos (t*g k)*w k) (correlationReal g w t) := by
    intro t _
    exact (term_summable g w hw hs t).hasSum
  have hsum : HasSum (fun k : ℕ => ∫ t in (0:ℝ)..T, Real.cos (t*g k)*w k)
      (∫ t in (0:ℝ)..T, correlationReal g w t) :=
    intervalIntegral.hasSum_integral (μ := volume) (a := (0:ℝ)) (b := T) hi hs hc hb hh
  rw [← hsum.tsum_eq]
  exact tsum_congr fun k => intervalIntegral.integral_mul_const
#print axioms term_summable
#print axioms integral_series
end QCAL.Gradus093
