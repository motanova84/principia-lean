import Mathlib
noncomputable section
namespace QCAL.ArchimedeaIntegralis
def reflection (g : ℝ → ℂ) : ℝ → ℂ := fun v => g (-v)
def dualDifference (g : ℝ → ℂ) (v : ℝ) : ℂ := 2*g 0-g v-g (-v)
theorem reflection_involution (g : ℝ → ℂ) : reflection (reflection g)=g := by
  funext v
  simp [reflection]
theorem dual_difference_even (g : ℝ → ℂ) (v : ℝ) :
    dualDifference g (-v)=dualDifference g v := by
  simp only [dualDifference,neg_neg]
  ring
theorem dual_difference_invariant (g : ℝ → ℂ) (v : ℝ) :
    dualDifference (reflection g) v=dualDifference g v := by
  simp only [dualDifference,reflection,neg_zero,neg_neg]
  ring
theorem dual_difference_origin (g : ℝ → ℂ) : dualDifference g 0=0 := by
  simp only [dualDifference,neg_zero]
  ring
theorem dual_semidensity (v : ℝ) : Real.exp (-v/2)*Real.exp (v/2)=1 := by
  rw [← Real.exp_add, show -v/2+v/2=0 by ring, Real.exp_zero]
theorem residual_correct_sign (T P W : ℂ) : T+P=W ↔ T=W-P := by
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring
#print axioms reflection_involution
#print axioms dual_difference_even
#print axioms dual_difference_invariant
#print axioms dual_difference_origin
#print axioms dual_semidensity
#print axioms residual_correct_sign
end QCAL.ArchimedeaIntegralis
