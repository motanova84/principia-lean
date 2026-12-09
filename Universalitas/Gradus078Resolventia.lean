import Mathlib
noncomputable section
namespace QCAL.Gradus078
abbrev L2 := lp (fun _ : ℕ => ℂ) 2
lemma denom (a : ℝ) : 1 ≤ ‖(a : ℂ) + Complex.I‖ ∧ 1 ≤ ‖(a : ℂ) - Complex.I‖ := by
  constructor
  · have h : ‖(a : ℂ) + Complex.I‖ ^ 2 = a^2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    nlinarith [norm_nonneg ((a : ℂ) + Complex.I), sq_nonneg a]
  · have h : ‖(a : ℂ) - Complex.I‖ ^ 2 = a^2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    nlinarith [norm_nonneg ((a : ℂ) - Complex.I), sq_nonneg a]
def Rplus (g : ℕ → ℝ) (y : L2) : L2 :=
  ⟨fun k => y k / ((g k : ℂ) + Complex.I), by
    refine y.2.of_norm_le fun k => ?_
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (denom (g k)).1⟩
def Rminus (g : ℕ → ℝ) (y : L2) : L2 :=
  ⟨fun k => y k / ((g k : ℂ) - Complex.I), by
    refine y.2.of_norm_le fun k => ?_
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (denom (g k)).2⟩
theorem contractive (g : ℕ → ℝ) (y : L2) :
    ‖Rplus g y‖ ≤ ‖y‖ ∧ ‖Rminus g y‖ ≤ ‖y‖ := by
  constructor
  · apply lp.norm_le_norm_of_forall_norm_le
    intro k
    change ‖y k / ((g k : ℂ) + Complex.I)‖ ≤ ‖y k‖
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (denom (g k)).1
  · apply lp.norm_le_norm_of_forall_norm_le
    intro k
    change ‖y k / ((g k : ℂ) - Complex.I)‖ ≤ ‖y k‖
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (denom (g k)).2
#print axioms contractive
end QCAL.Gradus078
