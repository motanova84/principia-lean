import Mathlib
/-! II.042 — Model parameters, not a derivation of universal vacuum constants. -/
noncomputable section
namespace QCAL.InvariantiaScalae
def f0 : ℝ := 1417001/10000
def coherence : ℝ := 999999/1000000
def omega0 : ℝ := 2*Real.pi*f0
def damping : ℝ := (1-coherence)*omega0
def stiffness (phi : ℝ) : ℝ := phi^2*omega0^2
def upperFrequency (f phi : ℝ) : ℝ := f*phi
def lowerFrequency (f phi : ℝ) : ℝ := f/phi
theorem golden_product (f phi : ℝ) (hp : phi ≠ 0) :
    upperFrequency f phi*lowerFrequency f phi=f^2 := by
  unfold upperFrequency lowerFrequency
  field_simp [hp] <;> ring
theorem golden_difference (f phi : ℝ) (hp : phi ≠ 0)
    (hgold : phi^2=phi+1) :
    upperFrequency f phi-lowerFrequency f phi=f := by
  unfold upperFrequency lowerFrequency
  field_simp [hp] <;> nlinarith [congrArg (fun x : ℝ => f*x) hgold]
theorem golden_recurrence (f phi : ℝ) (hgold : phi^2=phi+1) :
    f*phi^2=f*phi+f := by rw [hgold]; ring
theorem f0_positive : 0<f0 := by norm_num [f0]
theorem coherence_bounds : 0<coherence ∧ coherence<1 := by norm_num [coherence]
theorem omega_positive : 0<omega0 := by
  unfold omega0
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) f0_positive
theorem damping_positive : 0<damping := by
  unfold damping
  exact mul_pos (sub_pos.mpr coherence_bounds.2) omega_positive
theorem stiffness_positive (phi : ℝ) (hp : 0<phi) : 0<stiffness phi := by
  unfold stiffness
  have hw := omega_positive
  positivity
theorem transverse_energy_dissipation (z velocity accel gamma kappa : ℝ)
    (hgamma : 0≤gamma)
    (equation : accel+2*gamma*velocity+kappa*z=0) :
    velocity*accel+kappa*z*velocity=-2*gamma*velocity^2 ∧
    velocity*accel+kappa*z*velocity≤0 := by
  have heq : velocity*accel+kappa*z*velocity=-2*gamma*velocity^2 := by
    calc
      _ = velocity*(accel+2*gamma*velocity+kappa*z)-2*gamma*velocity^2 := by ring
      _ = _ := by rw [equation]; ring
  refine ⟨heq,?_⟩
  rw [heq]
  have h := mul_nonneg hgamma (sq_nonneg velocity)
  nlinarith
theorem stationary_neck (z kappa : ℝ) (hk : 0<kappa) (hstat : kappa*z=0) :
    z=0 := (mul_eq_zero.mp hstat).resolve_left (ne_of_gt hk)
theorem viscous_scale_correspondence (nu rate : ℝ) (hn : 0<nu) (hr : 0<rate) :
    (nu/rate)^2=nu^3/(nu*rate^2) := by
  field_simp [ne_of_gt hn,ne_of_gt hr] <;> ring
#print axioms golden_product
#print axioms golden_difference
#print axioms golden_recurrence
#print axioms f0_positive
#print axioms coherence_bounds
#print axioms omega_positive
#print axioms damping_positive
#print axioms stiffness_positive
#print axioms transverse_energy_dissipation
#print axioms stationary_neck
#print axioms viscous_scale_correspondence
end QCAL.InvariantiaScalae
