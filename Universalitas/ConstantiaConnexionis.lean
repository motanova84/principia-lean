import Mathlib
/-! II.051 — Constantia Connexionis. Scalar reduction of Sigma_g × S¹.
JMMB · QCAL. Not a proof of Einstein–Maxwell equilibrium. -/
noncomputable section
namespace QCAL.ConstantiaConnexionis
def curvatureInvariant (h : ℝ) : ℝ := 16*Real.pi^2*h
def fluxInvariant (h m : ℝ) : ℝ := 2*Real.pi^2*m^2/h
theorem curvature_positive (h : ℝ) (hh : 0<h) : 0<curvatureInvariant h := by
  unfold curvatureInvariant
  have hp := Real.pi_pos
  positivity
theorem flux_positive (h m : ℝ) (hh : 0<h) (hm : m≠0) : 0<fluxInvariant h m := by
  unfold fluxInvariant
  have hp := Real.pi_pos
  have hm2 : 0<m^2 := sq_pos_of_ne_zero hm
  positivity
theorem invariant_ratio (h m : ℝ) (hh : 0<h) :
    fluxInvariant h m/curvatureInvariant h=m^2/(8*h^2) := by
  unfold fluxInvariant curvatureInvariant
  field_simp [ne_of_gt hh,Real.pi_ne_zero] <;> ring
def selectedScale (a b h m : ℝ) : ℝ :=
  Real.sqrt ((b*fluxInvariant h m)/(a*curvatureInvariant h))
theorem selected_scale_positive (a b h m : ℝ) (ha : 0<a) (hb : 0<b)
    (hh : 0<h) (hm : m≠0) : 0<selectedScale a b h m := by
  unfold selectedScale
  exact Real.sqrt_pos.2 (div_pos (mul_pos hb (flux_positive h m hh hm))
    (mul_pos ha (curvature_positive h hh)))
theorem selected_scale_squared (a b h m : ℝ) (ha : 0<a) (hb : 0<b)
    (hh : 0<h) : selectedScale a b h m^2=b*m^2/(8*a*h^2) := by
  have hp := Real.pi_pos
  unfold selectedScale
  have hn : 0≤(b*fluxInvariant h m)/(a*curvatureInvariant h) := by
    unfold fluxInvariant curvatureInvariant
    positivity
  rw [Real.sq_sqrt hn]
  unfold fluxInvariant curvatureInvariant
  field_simp [ne_of_gt ha,ne_of_gt hh,Real.pi_ne_zero] <;> ring
def frequency (c coupling h m : ℝ) : ℝ :=
  Real.sqrt 2*h*c/(Real.pi*|m|*coupling)
theorem frequency_flux_product (c coupling h m : ℝ) (hm : m≠0) (hc : coupling≠0) :
    frequency c coupling h m*|m|=Real.sqrt 2*h*c/(Real.pi*coupling) := by
  unfold frequency
  field_simp [abs_ne_zero.mpr hm,hc,Real.pi_ne_zero] <;> ring
def anisotropicAction (a b h m r L : ℝ) : ℝ :=
  L*(16*a*Real.pi^2*h+2*b*Real.pi^2*m^2/(h*r^2))
theorem anisotropic_no_minimum_in_L (a b h m r L : ℝ)
    (ha : 0<a) (hb : 0<b) (hh : 0<h) (hr : 0<r) (hL : 0<L) :
    ∃ L' : ℝ, 0<L' ∧ anisotropicAction a b h m r L'<anisotropicAction a b h m r L := by
  refine ⟨L/2, by positivity, ?_⟩
  have hp := Real.pi_pos
  have hcoef : 0<16*a*Real.pi^2*h+2*b*Real.pi^2*m^2/(h*r^2) := by positivity
  unfold anisotropicAction
  exact mul_lt_mul_of_pos_right (by linarith) hcoef
#print axioms curvature_positive
#print axioms flux_positive
#print axioms invariant_ratio
#print axioms selected_scale_positive
#print axioms selected_scale_squared
#print axioms frequency_flux_product
#print axioms anisotropic_no_minimum_in_L
end QCAL.ConstantiaConnexionis
