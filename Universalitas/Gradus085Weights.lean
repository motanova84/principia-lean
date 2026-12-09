import Mathlib
namespace QCAL.Gradus085
theorem weighted_cos_bounds (a w : ℝ) (hw : 0 ≤ w) :
    -w ≤ Real.cos a * w ∧ Real.cos a * w ≤ w := by
  constructor
  · calc
      -w = (-1 : ℝ) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos a) hw
  · calc
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right (Real.cos_le_one a) hw
      _ = _ := one_mul _
theorem finite_bounds (g w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (t : ℝ) (s : Finset ℕ) :
    -(∑ k ∈ s, w k) ≤ ∑ k ∈ s, Real.cos (t*g k)*w k ∧
    (∑ k ∈ s, Real.cos (t*g k)*w k) ≤ ∑ k ∈ s, w k := by
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => (weighted_cos_bounds (t*g k) (w k) (hw k)).1
  · exact Finset.sum_le_sum fun k _ => (weighted_cos_bounds (t*g k) (w k) (hw k)).2
#print axioms weighted_cos_bounds
#print axioms finite_bounds
end QCAL.Gradus085
