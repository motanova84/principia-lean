import Mathlib
noncomputable section
namespace QCAL.ConsistentiaEtResolventia

def garganta (rho : ℂ) : ℝ := ((rho.re-1/2)*Real.goldenRatio)^2
def parametroEspectral (rho : ℂ) : ℂ := -Complex.I*(rho-1/2)
def defectoNS (P nu D : ℝ) : ℝ := max 0 (P-nu*D)

theorem colapso_universal_imposible
    {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (E : X →ₗ[ℂ] Z) (F : Y →ₗ[ℂ] Z)
    (h : ∀ (rho : ℂ) (x : X) (y : Y), E x-F y=0 → garganta rho=0) :
    False := by
  have hh := h 0 0 0 (by simp)
  have hp := Real.goldenRatio_pos
  unfold garganta at hh
  norm_num at hh
  nlinarith [sq_pos_of_pos hp]

theorem parametro_im (rho : ℂ) :
    (parametroEspectral rho).im = -(rho.re-1/2) := by
  simp [parametroEspectral, Complex.mul_im]

theorem parametro_real_iff (rho : ℂ) :
    (parametroEspectral rho).im=0 ↔ rho.re=1/2 := by
  rw [parametro_im]
  constructor <;> intro h <;> linarith

theorem garganta_defecto_espectral (rho : ℂ) :
    garganta rho=Real.goldenRatio^2*(parametroEspectral rho).im^2 := by
  rw [parametro_im]
  unfold garganta
  ring

theorem eigenvalue_real_from_symmetry (lam : ℂ) (N : ℝ)
    (hN : 0<N) (h : starRingEnd ℂ lam*(N:ℂ)=lam*(N:ℂ)) :
    lam.im=0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hc := mul_right_cancel₀ hn h
  have hi := congrArg Complex.im hc
  simp at hi
  linarith

theorem colapso_desde_realidad (rho : ℂ)
    (h : (parametroEspectral rho).im=0) : garganta rho=0 := by
  rw [garganta_defecto_espectral,h]
  ring

theorem defectoNS_nonnegative (P nu D : ℝ) : 0≤defectoNS P nu D :=
  le_max_left _ _

theorem defectoNS_zero_iff (P nu D : ℝ) :
    defectoNS P nu D=0 ↔ P≤nu*D := by
  unfold defectoNS
  constructor
  · intro h
    have hh := le_max_right (0:ℝ) (P-nu*D)
    rw [h] at hh
    linarith
  · intro h
    exact max_eq_left (by linarith)

theorem balance_defecto (P nu D dE : ℝ)
    (h : dE+nu*D≤P) : dE≤defectoNS P nu D := by
  exact le_trans (show dE≤P-nu*D by linarith) (le_max_right _ _)

theorem cierre_condicional (rho : ℂ) (P nu D dE : ℝ)
    (hs : (parametroEspectral rho).im=0)
    (hn : defectoNS P nu D=0) (hb : dE+nu*D≤P) :
    rho.re=1/2 ∧ garganta rho=0 ∧ dE≤0 := by
  have h := balance_defecto P nu D dE hb
  rw [hn] at h
  exact ⟨(parametro_real_iff rho).mp hs,colapso_desde_realidad rho hs,h⟩

def denominator (g a b : ℝ) : ℂ := (g:ℂ)-((a:ℂ)+Complex.I*(b:ℂ))

theorem denominator_im (g a b : ℝ) : (denominator g a b).im = -b := by
  simp [denominator, Complex.mul_im]

theorem denominator_ne_zero (g a b : ℝ) (hb : b≠0) :
    denominator g a b≠0 := by
  intro h
  have hi := congrArg Complex.im h
  rw [denominator_im] at hi
  simp at hi
  exact hb hi

theorem resolvent_identity (g a b : ℝ) (hb : b≠0) (y : ℂ) :
    denominator g a b*(y/denominator g a b)=y := by
  field_simp [denominator_ne_zero g a b hb]

theorem nonreal_mode_impossible (g a b : ℝ) (hb : b≠0) (u : ℂ)
    (h : denominator g a b*u=0) : u=0 :=
  (mul_eq_zero.mp h).resolve_left (denominator_ne_zero g a b hb)

theorem graph_norm_identity (g x : ℝ) :
    x^2+(g*x)^2=(1+g^2)*x^2 := by ring

theorem graph_norm_dominates (g x : ℝ) : x^2≤(1+g^2)*x^2 := by
  rw [← graph_norm_identity]
  nlinarith [sq_nonneg (g*x)]

theorem residual_bound_finite {n : ℕ} (g : Fin n → ℝ)
    (a b : ℝ) (x : Fin n → ℝ) :
    (∑ k, b^2*x k^2) ≤ ∑ k, ((g k-a)^2+b^2)*x k^2 := by
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [sq_nonneg (g k-a)]

theorem throat_residual_bound (rho : ℂ) (R : ℝ)
    (hR : 0≤R) (h : |(parametroEspectral rho).im|≤R) :
    garganta rho ≤ Real.goldenRatio^2*R^2 := by
  rw [garganta_defecto_espectral]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg_of_nonneg_of_le hR h1)]

#print axioms colapso_universal_imposible
#print axioms parametro_real_iff
#print axioms eigenvalue_real_from_symmetry
#print axioms cierre_condicional
#print axioms resolvent_identity
#print axioms residual_bound_finite
#print axioms throat_residual_bound
end QCAL.ConsistentiaEtResolventia
