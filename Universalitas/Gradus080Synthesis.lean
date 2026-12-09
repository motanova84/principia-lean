import Mathlib
noncomputable section
namespace QCAL.Gradus080
def defecto (P nu D : ℝ) := max 0 (P - nu * D)
theorem balance (P nu D dE : ℝ) (h : dE + nu * D ≤ P) :
    dE ≤ defecto P nu D := by
  exact le_trans (by linarith) (le_max_right _ _)
theorem balance_zero (P nu D dE : ℝ) (h : dE + nu * D ≤ P)
    (hz : defecto P nu D = 0) : dE ≤ 0 := by
  simpa [hz] using balance P nu D dE h
#print axioms balance
#print axioms balance_zero
end QCAL.Gradus080
