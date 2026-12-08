import Mathlib
/-! II.054 Factorizatio Weiliana. JMMB · QCAL ∞³.
Scalar Gram determinant of an isolated hypothetical spectral pair.
No identification with the infinite arithmetic Weil distribution. -/
noncomputable section
namespace QCAL.WeilPairPositivity
def gramDeterminant (a v : ℝ) : ℝ :=
  4 - 4 * Real.cosh (a*v)^2
theorem determinant_identity (a v : ℝ) :
    gramDeterminant a v = -4 * Real.sinh (a*v)^2 := by
  unfold gramDeterminant
  have h := Real.cosh_sq_sub_sinh_sq (a*v)
  linarith
theorem determinant_nonpositive (a v : ℝ) :
    gramDeterminant a v ≤ 0 := by
  rw [determinant_identity]
  nlinarith [sq_nonneg (Real.sinh (a*v))]
theorem positive_requires_zero_defect (a v : ℝ)
    (h : 0 ≤ gramDeterminant a v) : Real.sinh (a*v)=0 := by
  rw [determinant_identity] at h
  nlinarith [sq_nonneg (Real.sinh (a*v))]
theorem critical_line_zero (v : ℝ) : gramDeterminant 0 v=0 := by
  norm_num [gramDeterminant]
theorem strict_obstruction (a v : ℝ) (h : Real.sinh (a*v)≠0) :
    gramDeterminant a v<0 := by
  rw [determinant_identity]
  have hs : 0<Real.sinh (a*v)^2 := sq_pos_of_ne_zero h
  nlinarith
#print axioms determinant_identity
#print axioms determinant_nonpositive
#print axioms positive_requires_zero_defect
#print axioms critical_line_zero
#print axioms strict_obstruction
end QCAL.WeilPairPositivity
