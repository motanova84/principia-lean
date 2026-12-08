import Mathlib
/-! JMMB · QCAL ∞³. Consolidated scalar formalization, II.055–II.062.
No claim of RH or global NS regularity. Infinite analytic identities are separate obligations.
-/
noncomputable section
namespace QCAL.ClausuraAudit

-- II.055: polarisation and conditional positivity
theorem polarization (r s p q : ℂ)
    (hp : p = 2*(r+s)) (hq : q = 2*Complex.I*(r-s)) :
    p-Complex.I*q=4*r := by
  rw [hp,hq]
  calc
    2*(r+s)-Complex.I*(2*Complex.I*(r-s)) =
      2*(r+s)-2*Complex.I^2*(r-s) := by ring
    _ = 4*r := by rw [Complex.I_sq]; ring

theorem norm_factor_positive {H : Type*} [NormedAddCommGroup H]
    (W : ℝ) (x : H) (h : W = ‖x‖^2) : 0 ≤ W := by
  rw [h]
  exact sq_nonneg _

-- II.056: positive defect, normalization
def hydro (P c D : ℝ) := max 0 (P-c*D)
theorem hydro_zero_iff (P c D : ℝ) :
    hydro P c D = 0 ↔ P ≤ c*D := by
  unfold hydro
  constructor
  · intro h
    have hh := le_max_right (0 : ℝ) (P-c*D)
    rw [h] at hh
    linarith
  · intro h
    exact max_eq_left (by linarith)

theorem normalized_bounds (p s : ℝ) (hp : 0 ≤ p) (hs : 0 < s) :
    0 ≤ p/(s+p) ∧ p/(s+p)<1 := by
  have hd : 0 < s+p := by linarith
  exact ⟨div_nonneg hp hd.le, (div_lt_iff₀ hd).2 (by linarith)⟩

theorem universal_collapse_impossible (g : ℝ) (hg : g ≠ 0)
    (h : ∀ r : ℝ, ((r-1/2)*g)^2=0) : False := by
  have hh := h 0
  have hp : ((0:ℝ)-1/2)*g=0 := by nlinarith
  rcases mul_eq_zero.mp hp with he | he
  · norm_num at he
  · exact hg he

-- II.057: common flow
def flow (g t x : ℝ) := Real.exp (-g*t)*x
theorem flow_composition (g t s x : ℝ) :
    flow g t (flow g s x) = flow g (t+s) x := by
  unfold flow
  rw [show -g*(t+s) = -g*t + -g*s by ring, Real.exp_add]
  ring

theorem intertwining {X Y D : Type*} (F : X → D) (G : Y → D)
    (U : X → X) (V : Y → Y) (S : D → D)
    (hF : ∀ x, F (U x)=S (F x)) (hG : ∀ y, G (V y)=S (G y))
    (x : X) (y : Y) (h : F x=G y) : F (U x)=G (V y) := by
  rw [hF,hG,h]

theorem fixed_point_zero (q d : ℝ) (hq : q<1) (h : q*d=d) : d=0 := by
  have hp : (1-q)*d=0 := by linarith
  exact (mul_eq_zero.mp hp).resolve_left (by linarith)

-- II.058: amplitude and nonlinear homogeneity
theorem amplitude_squared (p s : ℝ) (hp : 0 ≤ p) (hs : 0 < s) :
    (Real.sqrt (p/s))^2 = p/s :=
  Real.sq_sqrt (div_nonneg hp hs.le)

theorem cubic_obstruction (P c D : ℝ) (hp : 0 < P) :
    8*P-4*c*D ≠ 4*(P-c*D) := by
  intro h
  linarith

theorem integrated_balance (E E0 s I B : ℝ) (hs : 0 ≤ s)
    (hI : I ≤ B) (h : E ≤ E0+s*I) : E ≤ E0+s*B := by
  linarith [mul_le_mul_of_nonneg_left hI hs]

-- II.059: critical reflection
def dual (rho : ℂ) : ℂ := 1-starRingEnd ℂ rho
def spectral (rho : ℂ) : ℂ := -Complex.I*(rho-1/2)
theorem dual_fixed (rho : ℂ) : dual rho=rho ↔ rho.re=(1/2:ℝ) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp [dual] at hr
    linarith
  · intro h
    apply Complex.ext
    · simp [dual,h] <;> norm_num
    · simp [dual]

theorem spectral_im (rho : ℂ) : (spectral rho).im = -(rho.re-1/2) := by
  simp [spectral,Complex.mul_im]

theorem spectral_real_iff (rho : ℂ) : (spectral rho).im=0 ↔ rho.re=(1/2:ℝ) := by
  rw [spectral_im]
  constructor <;> intro h <;> linarith

-- II.060: local prime transfer
def weight (p s : ℝ) := Real.exp (-s*Real.log p)
theorem weight_composition (p s t : ℝ) :
    weight p (s+t)=weight p s*weight p t := by
  unfold weight
  rw [show -(s+t)*Real.log p = -s*Real.log p + -t*Real.log p by ring, Real.exp_add]

theorem local_det2_positive (x : ℝ) (hx : x<1) :
    0 < (1-x)*Real.exp x :=
  mul_pos (sub_pos.mpr hx) (Real.exp_pos _)

-- II.061: unimodal obstruction and Jensen degree two
theorem unimodal_unique (a b x : ℂ) (hx : x≠0) (h : a*x=b*x) : a=b :=
  mul_right_cancel₀ hx h

theorem jensen_degree_two (a b c : ℝ) :
    0 ≤ (2*b)^2-4*a*c ↔ a*c≤b^2 := by
  constructor <;> intro h <;> nlinarith

-- II.062: independent trace and positive-square criterion
theorem fitted_trace (T P : ℂ) : T=(T-P)+P := by ring

theorem arbitrary_function_obstruction
    (h : ∀ (xi : ℂ → ℂ) (rho : ℂ),
      xi rho=0 → 0<rho.re → rho.re<1 → rho.re=(1/2:ℝ)) : False := by
  have hh := h (fun _ => 0) (1/4:ℂ) (by rfl) (by norm_num) (by norm_num)
  norm_num at hh

theorem positive_square_real (z : ℂ) (a : ℝ) (ha : 0<a)
    (h : z^2=(a:ℂ)) : z.im=0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two,Complex.mul_re] at hr
  simp [pow_two,Complex.mul_im] at hi
  by_contra hn
  have hp : z.re*z.im=0 := by nlinarith
  have hz : z.re=0 := (mul_eq_zero.mp hp).resolve_right hn
  rw [hz] at hr
  nlinarith [sq_nonneg z.im]

theorem finite_trace_obstruction (C w : ℝ) (hC : 0<C) (hw : 0<w)
    (h : ∀ e : ℝ, 0<e → w≤C*e) : False := by
  have he : 0<w/(2*C) := by positivity
  have hh := h (w/(2*C)) he
  have heq : C*(w/(2*C))=w/2 := by field_simp [ne_of_gt hC] <;> ring
  rw [heq] at hh
  linarith

#print axioms polarization
#print axioms norm_factor_positive
#print axioms hydro_zero_iff
#print axioms normalized_bounds
#print axioms universal_collapse_impossible
#print axioms flow_composition
#print axioms intertwining
#print axioms fixed_point_zero
#print axioms amplitude_squared
#print axioms cubic_obstruction
#print axioms integrated_balance
#print axioms dual_fixed
#print axioms spectral_im
#print axioms spectral_real_iff
#print axioms weight_composition
#print axioms local_det2_positive
#print axioms unimodal_unique
#print axioms jensen_degree_two
#print axioms fitted_trace
#print axioms arbitrary_function_obstruction
#print axioms positive_square_real
#print axioms finite_trace_obstruction
end QCAL.ClausuraAudit
