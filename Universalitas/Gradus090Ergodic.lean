import Mathlib
noncomputable section
namespace QCAL.Gradus090
open Filter Topology
def sincMode (a T : ℝ) : ℝ := if a = 0 then 1 else Real.sin (T*a)/(T*a)
theorem stationary (T : ℝ) : sincMode 0 T = 1 := by simp [sincMode]
theorem decay_bound (a T : ℝ) (ha : a ≠ 0) (hT : 0 < T) :
    |sincMode a T| ≤ 1/(T*|a|) := by
  rw [sincMode, if_neg ha, abs_div, abs_mul, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (mul_nonneg hT.le (abs_nonneg _))
theorem decay (a : ℝ) (ha : a ≠ 0) :
    Tendsto (sincMode a) atTop (𝓝 0) := by
  have hm : Tendsto (fun T : ℝ => T*|a|) atTop atTop :=
    tendsto_id.atTop_mul_const (abs_pos.mpr ha)
  have hu : Tendsto (fun T : ℝ => 1/(T*|a|)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp hm
  have hl : Tendsto (fun T : ℝ => -(1/(T*|a|))) atTop (𝓝 0) := by simpa using hu.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (abs_le.mp (decay_bound a T ha hT)).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (abs_le.mp (decay_bound a T ha hT)).2
#print axioms stationary
#print axioms decay_bound
#print axioms decay
end QCAL.Gradus090
