import Mathlib
/-! II.052 — Frequentia Ipsius Pi. JMMB · QCAL ∞³.
Circular kinematic identities; no intrinsic physical frequency of pi is asserted. -/
noncomputable section
namespace QCAL.FrequentiaIpsiusPi
def f0 : ℝ := 1417001/10000
def c0 : ℝ := 299792458
def radius (c f : ℝ) : ℝ := c/(2*Real.pi*f)
def diameter (c f : ℝ) : ℝ := c/(Real.pi*f)
def perimeter (c f : ℝ) : ℝ := c/f
def curvature (c f : ℝ) : ℝ := 2*Real.pi*f/c
theorem frequency_diameter (c f : ℝ) (hf : f≠0) :
    Real.pi*diameter c f*f=c := by
  unfold diameter
  field_simp [Real.pi_ne_zero,hf] <;> ring
theorem diameter_twice_radius (c f : ℝ) (hf : f≠0) :
    diameter c f=2*radius c f := by
  unfold diameter radius
  field_simp [Real.pi_ne_zero,hf] <;> ring
theorem pi_restitution (c f : ℝ) (hc : c≠0) (hf : f≠0) :
    perimeter c f/diameter c f=Real.pi := by
  unfold perimeter diameter
  field_simp [hc,hf,Real.pi_ne_zero] <;> ring
theorem radius_curvature_duality (c f : ℝ) (hc : c≠0) (hf : f≠0) :
    radius c f*curvature c f=1 := by
  unfold radius curvature
  field_simp [hc,hf,Real.pi_ne_zero]
theorem total_curvature (c f : ℝ) (hc : c≠0) (hf : f≠0) :
    curvature c f*perimeter c f=2*Real.pi := by
  unfold curvature perimeter
  field_simp [hc,hf] <;> ring
theorem diameter_scaling (c f lam : ℝ) (hf : f≠0) (hl : lam≠0) :
    diameter c (lam*f)=diameter c f/lam := by
  unfold diameter
  field_simp [Real.pi_ne_zero,hf,hl] <;> ring
theorem curvature_scaling (c f lam : ℝ) (hc : c≠0) :
    curvature c (lam*f)=lam*curvature c f := by
  unfold curvature
  field_simp [hc] <;> ring
theorem diameter_frequency_invariant (c f : ℝ) (hf : f≠0) :
    diameter c f*f=c/Real.pi := by
  unfold diameter
  field_simp [Real.pi_ne_zero,hf] <;> ring
theorem normalized_restitution (x y : ℝ) (hx : 0<x) (hxy : x*y=1) :
    1≤(x+y)/2 := by
  have he : x*(x+y-2)=(x-1)^2 := by nlinarith
  have hn : 0≤x*(x+y-2) := by rw [he]; exact sq_nonneg _
  have hs : 0≤x+y-2 := by
    by_contra! h
    exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hx h)
  linarith
theorem normalized_unique_origin (x y : ℝ) (hxy : x*y=1) (hs : x+y=2) :
    x=1 ∧ y=1 := by
  have h : (x-1)^2=0 := by
    nlinarith [congrArg (fun t : ℝ => x*t) hs]
  have hx : x=1 := by nlinarith
  exact ⟨hx,by linarith⟩
#print axioms frequency_diameter
#print axioms diameter_twice_radius
#print axioms pi_restitution
#print axioms radius_curvature_duality
#print axioms total_curvature
#print axioms diameter_scaling
#print axioms curvature_scaling
#print axioms diameter_frequency_invariant
#print axioms normalized_restitution
#print axioms normalized_unique_origin
end QCAL.FrequentiaIpsiusPi
