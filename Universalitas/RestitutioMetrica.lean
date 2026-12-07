import Mathlib
noncomputable section
namespace QCAL.RestitutioMetrica
def weight (v : ℝ) : ℝ := Real.exp (-v / 2)
def reflection (f : ℝ → ℝ) (v : ℝ) : ℝ := Real.exp v * f (-v)
theorem weight_positive (v : ℝ) : 0 < weight v := Real.exp_pos _
theorem duality (v : ℝ) : weight v * weight (-v) = 1 := by
  unfold weight
  rw [← Real.exp_add]
  have h : -v / 2 + -(-v) / 2 = 0 := by ring
  rw [h, Real.exp_zero]
theorem reflection_involution (f : ℝ → ℝ) (v : ℝ) :
    reflection (reflection f) v = f v := by
  unfold reflection
  rw [neg_neg, ← mul_assoc, ← Real.exp_add]
  simp
theorem metric_det (p v : ℝ) :
    Real.exp (-v) * 1 * (p^2 * Real.exp (-v)) = p^2 * Real.exp (-2*v) := by
  calc
    _ = p^2 * (Real.exp (-v) * Real.exp (-v)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 1 <;> ring
#print axioms weight_positive
#print axioms duality
#print axioms reflection_involution
#print axioms metric_det
end QCAL.RestitutioMetrica
