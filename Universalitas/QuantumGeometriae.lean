import Mathlib
/-! II.050 — Quantum Geometriae. Scalar formulas, not formalized manifold integrals.
JMMB · QCAL ∞³. No RH or NS3D proof. -/
noncomputable section
namespace QCAL.QuantumGeometriae
def curvatureIntegral (phi V : ℝ) : ℝ := 12*Real.pi^2*phi*Real.sinh V
def fluxIntegral (phi m V : ℝ) : ℝ := 2*m^2/phi*Real.sinh V
def relativeInvariant (phi m : ℝ) : ℝ := m^2/(6*Real.pi^2*phi^2)
theorem curvature_positive (phi V : ℝ) (hp : 0<phi) (hV : 0<V) :
    0<curvatureIntegral phi V := by
  unfold curvatureIntegral
  have hs : 0<Real.sinh V := Real.sinh_pos_iff.mpr hV
  have hpi := Real.pi_pos
  positivity
theorem flux_positive (phi m V : ℝ) (hp : 0<phi) (hm : m≠0) (hV : 0<V) :
    0<fluxIntegral phi m V := by
  unfold fluxIntegral
  have hs : 0<Real.sinh V := Real.sinh_pos_iff.mpr hV
  have hm2 : 0<m^2 := sq_pos_of_ne_zero hm
  positivity
theorem cutoff_independent (phi m V : ℝ) (hp : phi≠0) (hs : Real.sinh V≠0) :
    fluxIntegral phi m V / curvatureIntegral phi V = relativeInvariant phi m := by
  unfold fluxIntegral curvatureIntegral relativeInvariant
  field_simp [hp,hs,Real.pi_ne_zero] <;> ring
def shiftedCurvature (phi V center : ℝ) : ℝ := Real.exp (-center)*curvatureIntegral phi V
def shiftedFlux (phi m V center : ℝ) : ℝ := Real.exp center*fluxIntegral phi m V
theorem center_dependence (R F center : ℝ) (hR : R≠0) :
    (Real.exp center*F)/(Real.exp (-center)*R)=Real.exp (2*center)*(F/R) := by
  rw [Real.exp_neg]
  have he := ne_of_gt (Real.exp_pos center)
  have he2 : Real.exp (2*center)=Real.exp center*Real.exp center := by
    rw [show 2*center=center+center by ring,Real.exp_add]
  rw [he2]
  field_simp [hR,he] <;> ring
def normalizedAction (a b phi m l : ℝ) : ℝ :=
  12*a*Real.pi^2*phi*l+2*b*m^2/(phi*l)
theorem action_factorization (a b phi m V l : ℝ) (hp : phi≠0) (hl : l≠0) :
    a*curvatureIntegral phi V*l+b*fluxIntegral phi m V/l=
      Real.sinh V*normalizedAction a b phi m l := by
  unfold curvatureIntegral fluxIntegral normalizedAction
  field_simp [hp,hl] <;> ring
theorem closed_flux_constraint (qPrime coefficient : ℝ) (hc : coefficient≠0)
    (hclosed : qPrime*coefficient=0) : qPrime=0 :=
  (mul_eq_zero.mp hclosed).resolve_right hc
theorem absolute_bridge_impossible (phi : ℝ) (hp : phi≠0) (P : Prop)
    (bridge : ∀ r : ℝ, ((r-1/2)*phi)^2≤0 ↔ P) : False := by
  have hhalf : (((1/2 : ℝ)-1/2)*phi)^2≤0 := by simp
  have hP : P := (bridge (1/2)).mp hhalf
  have hzero := (bridge 0).mpr hP
  have hs : (((0 : ℝ)-1/2)*phi)^2=0 := le_antisymm hzero (sq_nonneg _)
  have hprod : ((0 : ℝ)-1/2)*phi=0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h | h
  · norm_num at h
  · exact hp h
#print axioms curvature_positive
#print axioms flux_positive
#print axioms cutoff_independent
#print axioms center_dependence
#print axioms action_factorization
#print axioms closed_flux_constraint
#print axioms absolute_bridge_impossible
end QCAL.QuantumGeometriae
