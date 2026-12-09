import Mathlib
noncomputable section
namespace QCAL.Gradus084
abbrev L2 := lp (fun _ : ℕ => ℂ) 2
def domain (g : ℕ → ℝ) (u : L2) : Prop := Memℓp (fun k => (g k : ℂ) * u k) 2
-- Conditional coordinate-to-domain lemma, not yet the full strong generator theorem.
theorem domain_of_coordinate_limit (g : ℕ → ℝ) (u w : L2)
    (h : ∀ k, w k = -Complex.I * ((g k : ℂ) * u k)) : domain g u := by
  unfold domain
  refine w.2.of_norm_le fun k => ?_
  rw [h k, norm_mul, norm_neg, Complex.norm_I, one_mul]
#print axioms domain_of_coordinate_limit
end QCAL.Gradus084
