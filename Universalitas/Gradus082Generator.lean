import Mathlib
noncomputable section
namespace QCAL.Gradus082
def phase (a t : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (a : ℂ))
theorem scalar_derivative (a : ℝ) (c : ℂ) :
    HasDerivAt (fun t : ℝ => phase a t * c) (-Complex.I * ((a : ℂ) * c)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => (-Complex.I * (a : ℂ)) * (t : ℂ)) (-Complex.I * (a : ℂ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-Complex.I * (a : ℂ)))
  have harg : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ) * (a : ℂ)) (-Complex.I * (a : ℂ)) 0 := by
    apply hlin.congr_of_eventuallyEq
    filter_upwards with t
    ring
  have he : HasDerivAt (fun t : ℝ => phase a t) (-Complex.I * (a : ℂ)) 0 := by
    simpa [phase] using harg.cexp
  convert he.mul_const c using 1 <;> ring
#print axioms scalar_derivative
end QCAL.Gradus082
