import Mathlib
noncomputable section
namespace QCAL.Gradus089
open MeasureTheory intervalIntegral
def mean (f : ℝ → ℝ) (T : ℝ) : ℝ := (1/T) * ∫ t in (0:ℝ)..T, f t
theorem integrable_of_continuous (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) :
    IntervalIntegrable f volume 0 T := hf.intervalIntegrable _ _
theorem integral_cos_mode (a T : ℝ) :
    (a = 0 → (∫ t in (0:ℝ)..T, Real.cos (t*a)) = T) ∧
    (a ≠ 0 → (∫ t in (0:ℝ)..T, Real.cos (t*a)) = Real.sin (T*a)/a) := by
  constructor
  · intro h
    simp [h]
  · intro h
    have hd : ∀ t ∈ Set.uIcc (0:ℝ) T,
        HasDerivAt (fun x : ℝ => Real.sin (x*a)/a) (Real.cos (t*a)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x*a) a t := by simpa using (hasDerivAt_id t).mul_const a
      have h2 := ((Real.hasDerivAt_sin (t*a)).comp t h1).div_const a
      refine h2.congr_deriv ?_
      field_simp [h]
    have hi : IntervalIntegrable (fun t : ℝ => Real.cos (t*a)) volume 0 T :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
    rw [integral_eq_sub_of_hasDerivAt hd hi]
    simp
#print axioms integrable_of_continuous
#print axioms integral_cos_mode
end QCAL.Gradus089
