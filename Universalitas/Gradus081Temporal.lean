import Mathlib
noncomputable section
namespace QCAL.Gradus081
abbrev L2 := lp (fun _ : ℕ => ℂ) 2
def phase (a t : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (a : ℂ))
lemma phase_norm (a t : ℝ) : ‖phase a t‖ = 1 := by
  unfold phase
  have h : -Complex.I * (t : ℂ) * (a : ℂ) = ((-(t*a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
lemma phase_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]
lemma phase_add (a t s : ℝ) : phase a (t+s) = phase a t * phase a s := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
def U (g : ℕ → ℝ) (t : ℝ) (y : L2) : L2 :=
  ⟨fun k => phase (g k) t * y k, by
    refine y.2.of_norm_le fun k => ?_
    rw [norm_mul, phase_norm, one_mul]⟩
theorem group_zero (g : ℕ → ℝ) (y : L2) : U g 0 y = y := by
  ext k
  change phase (g k) 0 * y k = y k
  rw [phase_zero, one_mul]
theorem group_add (g : ℕ → ℝ) (t s : ℝ) (y : L2) : U g (t+s) y = U g t (U g s y) := by
  ext k
  change phase (g k) (t+s) * y k = phase (g k) t * (phase (g k) s * y k)
  rw [phase_add, mul_assoc]
theorem isometry_norm (g : ℕ → ℝ) (t : ℝ) (y : L2) : ‖U g t y‖ = ‖y‖ := by
  apply le_antisymm <;> apply lp.norm_le_norm_of_forall_norm_le <;> intro k
  · change ‖phase (g k) t * y k‖ ≤ ‖y k‖
    rw [norm_mul, phase_norm, one_mul]
  · change ‖y k‖ ≤ ‖phase (g k) t * y k‖
    rw [norm_mul, phase_norm, one_mul]
#print axioms group_add
#print axioms isometry_norm
end QCAL.Gradus081
