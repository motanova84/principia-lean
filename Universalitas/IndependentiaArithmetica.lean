import Mathlib
noncomputable section
namespace QCAL.IndependentiaArithmetica
def localQuadratic (gold : ℝ) (z : ℂ) : ℝ := gold^2*‖z‖^2+z.re^2
theorem local_nonnegative (gold : ℝ) (z : ℂ) : 0 ≤ localQuadratic gold z := by
  unfold localQuadratic
  positivity
theorem local_zero (gold : ℝ) : localQuadratic gold 0=0 := by simp [localQuadratic]
theorem local_one_positive (gold : ℝ) : 0<localQuadratic gold 1 := by
  simpa [localQuadratic] using (show 0<gold^2+1 by nlinarith [sq_nonneg gold])
theorem compensatory_term_zero (A R P G : ℝ) (hA : A=P) (hR : R=G) :
    (A+R)-(P+G)=0 := by rw [hA,hR]; ring
theorem local_translation_obstruction (gold : ℝ)
    (h : localQuadratic gold 1=localQuadratic gold 0) : False := by
  have hp := local_one_positive gold
  rw [h,local_zero] at hp
  exact (lt_irrefl 0) hp
theorem difference_square_identity (x y : ℝ) : (x-y)^2=x^2+y^2-2*x*y := by ring
theorem correlation_from_difference (N C D : ℝ) (h : D=2*N-2*C) :
    2*C=2*N-D := by linarith
theorem domination_iff_positivity (E D : ℝ) : 0≤E-D ↔ D≤E := sub_nonneg
theorem weil_from_domination (W E D : ℝ) (h : W=E-D) (hd : D≤E) : 0≤W := by
  rw [h]; exact sub_nonneg.mpr hd
theorem approximate_domination (W E D eps : ℝ) (h : W=E-D) (hd : D≤E+eps) :
    -eps≤W := by linarith
#print axioms local_nonnegative
#print axioms local_zero
#print axioms local_one_positive
#print axioms compensatory_term_zero
#print axioms local_translation_obstruction
#print axioms difference_square_identity
#print axioms correlation_from_difference
#print axioms domination_iff_positivity
#print axioms weil_from_domination
#print axioms approximate_domination
end QCAL.IndependentiaArithmetica
