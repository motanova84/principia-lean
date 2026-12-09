import Mathlib
noncomputable section
namespace QCAL.Gradus083
-- Partial candidate: scalar error bound derived from the chord estimate.
-- The chord estimate and the dominated-series lifting must be discharged separately.
theorem scalar_error_bound (a t : ℝ) (z : ℂ) (ht : t ≠ 0)
    (hchord : ‖z - 1‖ ≤ |t| * |a|) :
    ‖(t : ℂ)⁻¹ * (z - 1) + Complex.I * (a : ℂ)‖ ≤ 2 * |a| := by
  calc
    _ ≤ ‖(t : ℂ)⁻¹ * (z - 1)‖ + ‖Complex.I * (a : ℂ)‖ := norm_add_le _ _
    _ = |t|⁻¹ * ‖z - 1‖ + |a| := by simp [norm_mul, norm_inv]
    _ ≤ |t|⁻¹ * (|t| * |a|) + |a| := by gcongr
    _ = 2 * |a| := by
      have hh : |t| ≠ 0 := abs_ne_zero.mpr ht
      field_simp [hh]
      <;> ring
#print axioms scalar_error_bound
end QCAL.Gradus083
