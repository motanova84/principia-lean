import Mathlib
/-! II.049 — Origo Actionis. JMMB · QCAL ∞³.
Scalar consequences of assumed geometric scaling laws. -/
noncomputable section
namespace QCAL.OrigoActionis
structure GeometricAction where
  a : ℝ
  b : ℝ
  curvatureInvariant : ℝ
  fluxInvariant : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  curvature_pos : 0 < curvatureInvariant
  flux_pos : 0 < fluxInvariant
def alpha (G : GeometricAction) : ℝ := G.a*G.curvatureInvariant
def beta (G : GeometricAction) : ℝ := G.b*G.fluxInvariant
theorem alpha_positive (G : GeometricAction) : 0<alpha G := mul_pos G.a_pos G.curvature_pos
theorem beta_positive (G : GeometricAction) : 0<beta G := mul_pos G.b_pos G.flux_pos
def selectedScale (G : GeometricAction) : ℝ := Real.sqrt (beta G/alpha G)
theorem scale_positive (G : GeometricAction) : 0<selectedScale G := by
  unfold selectedScale
  exact Real.sqrt_pos.2 (div_pos (beta_positive G) (alpha_positive G))
theorem equilibrium (G : GeometricAction) : alpha G*selectedScale G^2=beta G := by
  unfold selectedScale
  rw [Real.sq_sqrt (le_of_lt (div_pos (beta_positive G) (alpha_positive G)))]
  field_simp [ne_of_gt (alpha_positive G)]
def geometricAction (G : GeometricAction) (l : ℝ) : ℝ := alpha G*l+beta G/l
theorem geometric_reduction (G : GeometricAction) (l curvature flux : ℝ)
    (hcurv : curvature=l*G.curvatureInvariant)
    (hflux : flux=G.fluxInvariant/l) :
    G.a*curvature+G.b*flux=geometricAction G l := by
  rw [hcurv,hflux]
  unfold geometricAction alpha beta
  ring
theorem exact_action_defect (G : GeometricAction) (l : ℝ) (hl : 0<l) :
    geometricAction G l-geometricAction G (selectedScale G)=
      alpha G/l*(l-selectedScale G)^2 := by
  have hs := scale_positive G
  have he := equilibrium G
  unfold geometricAction
  rw [← he]
  field_simp [ne_of_gt hl, ne_of_gt hs] <;> ring
theorem absolute_minimum (G : GeometricAction) (l : ℝ) (hl : 0<l) :
    geometricAction G (selectedScale G)≤geometricAction G l := by
  have h := mul_nonneg (le_of_lt (div_pos (alpha_positive G) hl)) (sq_nonneg (l-selectedScale G))
  rw [← exact_action_defect G l hl] at h
  linarith
theorem equal_contributions (G : GeometricAction) :
    alpha G*selectedScale G=beta G/selectedScale G := by
  apply (eq_div_iff (ne_of_gt (scale_positive G))).2
  calc
    _=alpha G*selectedScale G^2 := by ring
    _=beta G := equilibrium G
def frequency (G : GeometricAction) (c : ℝ) : ℝ := c/(2*Real.pi*selectedScale G)
theorem frequency_positive (G : GeometricAction) (c : ℝ) (hc : 0<c) :
    0<frequency G c := by
  unfold frequency
  exact div_pos hc (mul_pos (mul_pos (by norm_num) Real.pi_pos) (scale_positive G))
#print axioms alpha_positive
#print axioms beta_positive
#print axioms scale_positive
#print axioms equilibrium
#print axioms geometric_reduction
#print axioms exact_action_defect
#print axioms absolute_minimum
#print axioms equal_contributions
#print axioms frequency_positive
end QCAL.OrigoActionis
