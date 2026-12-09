import Mathlib
/-! # QCAL — Geometria autonoma II.101–115
Autor: José Manuel Mota Burruezo
Reconstrucción algebraica candidata; compilación pendiente.
-/
noncomputable section
namespace QCAL.GeometriaAutonomaArchive
def detG (p v : ℝ) : ℝ := Real.exp (-v) * (p^2 * Real.exp (-v))
def density (p v : ℝ) : ℝ := p * Real.exp (-v)
theorem det_eq (p v : ℝ) : detG p v = p^2 * Real.exp (-2*v) := by
  unfold detG
  rw [show -2*v = -v + -v by ring, Real.exp_add]
  ring
theorem det_pos (p v : ℝ) (hp : 0 < p) : 0 < detG p v := by
  unfold detG
  positivity
theorem volume_sq (p v : ℝ) : density p v ^ 2 = detG p v := by
  unfold density detG
  ring
theorem exp_cancel (v : ℝ) : Real.exp v * Real.exp (-v) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
def energyDensity (p v : ℝ) (a b c : ℂ) : ℝ :=
  Real.exp v * ‖a‖^2 + ‖b‖^2 + p⁻¹^2 * Real.exp v * ‖c‖^2
theorem energy_nonneg (p v : ℝ) (a b c : ℂ) : 0 ≤ energyDensity p v a b c := by
  unfold energyDensity
  positivity
def potential (A v : ℝ) : ℝ := 1/4 + A * Real.exp v
theorem threshold (A v : ℝ) (hA : 0 ≤ A) : 1/4 ≤ potential A v := by
  unfold potential
  linarith [mul_nonneg hA (Real.exp_pos v).le]
theorem strict_threshold (A v : ℝ) (hA : 0 < A) : 1/4 < potential A v := by
  unfold potential
  linarith [mul_pos hA (Real.exp_pos v)]
def energy (g : ℝ) : ℝ := 1/4 + g^2
theorem energy_even (g : ℝ) : energy (-g) = energy g := by
  unfold energy
  ring
theorem energy_ge (g : ℝ) : 1/4 ≤ energy g := by
  unfold energy
  nlinarith [sq_nonneg g]
theorem energy_eq_iff (g : ℝ) : energy g = 1/4 ↔ g = 0 := by
  unfold energy
  constructor
  · intro h
    have hz : g^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hz
  · rintro rfl
    norm_num
theorem reflection (g : ℝ) :
    (1 : ℂ) - (1/2 + Complex.I * (g : ℂ)) = 1/2 + Complex.I * ((-g : ℝ) : ℂ) := by
  push_cast
  ring
theorem functional_symmetry (ξ : ℂ → ℂ) (h : ∀ s, ξ (1-s) = ξ s) (g : ℝ) :
    ξ (1/2 + Complex.I * ((-g : ℝ) : ℂ)) = ξ (1/2 + Complex.I * (g : ℂ)) := by
  rw [← reflection g]
  exact h _
theorem flow_balance (a b : ℂ) (h : a+b=0) : a = -b ∧ ‖a‖ = ‖b‖ := by
  have ha : a = -b := eq_neg_of_add_eq_zero_left h
  exact ⟨ha, by rw [ha, norm_neg]⟩
def throat (L c g : ℝ) : Prop := Real.cos (g*L) = c
theorem throat_even (L c g : ℝ) (h : throat L c g) : throat L c (-g) := by
  unfold throat at *
  rw [neg_mul, Real.cos_neg]
  exact h
def height (L : ℝ) (k : ℕ) : ℝ := (2*(k : ℝ)+1)*Real.pi/(2*L)
theorem phase_exact (L : ℝ) (hL : 0 < L) (k : ℕ) :
    height L k * L = Real.pi/2 + (k : ℝ)*Real.pi := by
  unfold height
  field_simp [ne_of_gt hL] <;> ring
theorem spacing (L : ℝ) (hL : 0 < L) (k : ℕ) :
    height L (k+1) - height L k = Real.pi/L := by
  unfold height
  push_cast
  field_simp [ne_of_gt hL] <;> ring
theorem height_pos (L : ℝ) (hL : 0 < L) (k : ℕ) : 0 < height L k := by
  unfold height
  positivity
theorem turning_point (A T : ℝ) (hA : 0 < A) (hT : 0 < T) :
    potential A (Real.log (T^2/A)) = energy T := by
  unfold potential energy
  rw [Real.exp_log (by positivity)]
  field_simp [ne_of_gt hA] <;> ring
theorem coefficient_ratio : (2/Real.pi : ℝ) = 4*(1/(2*Real.pi)) := by ring
#print axioms det_eq
#print axioms energy_nonneg
#print axioms phase_exact
#print axioms spacing
#print axioms turning_point
#print axioms coefficient_ratio
end QCAL.GeometriaAutonomaArchive

