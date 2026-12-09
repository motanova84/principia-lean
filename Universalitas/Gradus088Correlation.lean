import Mathlib
namespace QCAL.Gradus088
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem correlation_bound (u v : E) (h : ‖v‖ = ‖u‖) :
    ‖⟪u,v⟫_ℂ‖ ≤ ‖u‖^2 := by
  calc
    _ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = ‖u‖^2 := by rw [h, pow_two]
theorem energy_conditional (P nu D dE : ℝ) (hb : dE + nu*D ≤ P)
    (hz : max 0 (P-nu*D) = 0) : dE ≤ 0 := by
  have h : P-nu*D ≤ max 0 (P-nu*D) := le_max_right _ _
  linarith
#print axioms correlation_bound
#print axioms energy_conditional
end QCAL.Gradus088
