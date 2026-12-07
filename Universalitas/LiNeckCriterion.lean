import Mathlib

namespace QCAL.LiNeckCriterion

-- Algebraic core, independent of any hypothesis on zeta zeros.
theorem normSq_defect (x y : ℝ) :
    (x - 1)^2 + y^2 - (x^2 + y^2) = -2 * (x - 1/2) := by
  ring

theorem equal_distances_iff_critical (x y : ℝ) :
    (x - 1)^2 + y^2 = x^2 + y^2 ↔ x = 1/2 := by
  constructor
  · intro h
    nlinarith [normSq_defect x y]
  · intro h
    rw [h]
    ring

theorem modulus_defect (x y : ℝ) (hd : x^2 + y^2 ≠ 0) :
    ((x-1)^2+y^2)/(x^2+y^2)-1 =
      (-2*(x-1/2))/(x^2+y^2) := by
  field_simp [hd] <;> ring

-- Conditional stability: the coercivity bound must be independently proved.
theorem residual_controls_neck (c z delta : ℝ)
    (hc : 0 < c) (hb : c*z^2 ≤ |delta|) :
    z^2 ≤ |delta|/c := by
  apply (le_div_iff₀ hc).2
  simpa [mul_comm] using hb

theorem zero_residual_confines (c z delta : ℝ)
    (hc : 0 < c) (hb : c*z^2 ≤ |delta|) (hz : delta = 0) :
    z = 0 := by
  have h := residual_controls_neck c z delta hc hb
  rw [hz, abs_zero, zero_div] at h
  nlinarith [sq_nonneg z]

#print axioms normSq_defect
#print axioms equal_distances_iff_critical
#print axioms modulus_defect
#print axioms residual_controls_neck
#print axioms zero_residual_confines
end QCAL.LiNeckCriterion
