import Mathlib
/-! II.048 — Hierarchia Geometrica. JMMB · QCAL ∞³.
Exact scalar minimum; coefficients are inputs, not independently determined physical constants. -/
noncomputable section
namespace QCAL.HierarchiaGeometrica
structure Geometry where
  alpha : ℝ
  beta : ℝ
  c : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  c_pos : 0 < c
def action (G : Geometry) (l : ℝ) : ℝ := G.alpha*l+G.beta/l
def selectedScale (G : Geometry) : ℝ := Real.sqrt (G.beta/G.alpha)
theorem selectedScale_pos (G : Geometry) : 0 < selectedScale G := by
  unfold selectedScale
  exact Real.sqrt_pos.2 (div_pos G.beta_pos G.alpha_pos)
theorem selectedScale_sq (G : Geometry) : selectedScale G^2=G.beta/G.alpha := by
  unfold selectedScale
  exact Real.sq_sqrt (le_of_lt (div_pos G.beta_pos G.alpha_pos))
theorem equilibrium_identity (G : Geometry) : G.alpha*selectedScale G^2=G.beta := by
  rw [selectedScale_sq]
  field_simp [ne_of_gt G.alpha_pos]
theorem action_defect (G : Geometry) (l : ℝ) (hl : 0<l) :
    action G l-action G (selectedScale G)=G.alpha/l*(l-selectedScale G)^2 := by
  have hs := selectedScale_pos G
  have he := equilibrium_identity G
  unfold action
  rw [← he]
  field_simp [ne_of_gt hl, ne_of_gt hs] <;> ring
theorem global_minimum (G : Geometry) (l : ℝ) (hl : 0<l) :
    action G (selectedScale G)≤action G l := by
  have h := mul_nonneg (le_of_lt (div_pos G.alpha_pos hl)) (sq_nonneg (l-selectedScale G))
  rw [← action_defect G l hl] at h
  linarith
theorem unique_global_minimum (G : Geometry) (l : ℝ) (hl : 0<l) :
    action G l=action G (selectedScale G) ↔ l=selectedScale G := by
  constructor
  · intro h
    have hd := action_defect G l hl
    rw [h, sub_self] at hd
    have hz : (l-selectedScale G)^2=0 :=
      (mul_eq_zero.mp hd.symm).resolve_left (ne_of_gt (div_pos G.alpha_pos hl))
    nlinarith
  · intro h
    rw [h]
def normalizedAction (x : ℝ) : ℝ := (x+1/x)/2
theorem normalized_defect (x : ℝ) (hx : 0<x) :
    normalizedAction x-1=(x-1)^2/(2*x) := by
  unfold normalizedAction
  field_simp [ne_of_gt hx] <;> ring
theorem duality (x : ℝ) : normalizedAction x⁻¹=normalizedAction x := by
  simp [normalizedAction, one_div, add_comm]
theorem fixed_point (x : ℝ) (hx : 0<x) : x⁻¹=x ↔ x=1 := by
  constructor
  · intro h
    have hs : x*x=1 := by
      calc
        x*x=x⁻¹*x := congrArg (fun t : ℝ => t*x) h.symm
        _=1 := inv_mul_cancel₀ (ne_of_gt hx)
    nlinarith
  · intro h
    simp [h]
def circumference (G : Geometry) : ℝ := 2*Real.pi*selectedScale G
def frequency (G : Geometry) : ℝ := G.c/circumference G
theorem circumference_pos (G : Geometry) : 0<circumference G := by
  unfold circumference
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (selectedScale_pos G)
theorem frequency_pos (G : Geometry) : 0<frequency G :=
  div_pos G.c_pos (circumference_pos G)
theorem unique_phase_closure (G : Geometry) (f : ℝ) :
    circumference G*f=G.c ↔ f=frequency G := by
  unfold frequency
  constructor
  · intro h
    apply (eq_div_iff (ne_of_gt (circumference_pos G))).2
    linarith
  · intro h
    have hm := (eq_div_iff (ne_of_gt (circumference_pos G))).1 h
    linarith
#print axioms selectedScale_pos
#print axioms selectedScale_sq
#print axioms equilibrium_identity
#print axioms action_defect
#print axioms global_minimum
#print axioms unique_global_minimum
#print axioms normalized_defect
#print axioms duality
#print axioms fixed_point
#print axioms circumference_pos
#print axioms frequency_pos
#print axioms unique_phase_closure
end QCAL.HierarchiaGeometrica
