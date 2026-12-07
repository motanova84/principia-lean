import Mathlib

namespace QCAL.PrimeCombParity

/-! Finite algebraic identities for weighted reflected atoms.
Weights may subsequently be instantiated by von Mangoldt weights.
This does not prove the Weil–Guinand formula or RH.
Kernel audit pending. -/

def comb (w x : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, w n * (g (x n) + g (-x n))

theorem comb_reflection (w x : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ) :
    comb w x (fun t => g (-t)) N = comb w x g N := by
  unfold comb
  apply Finset.sum_congr rfl
  intro n hn
  simp only [neg_neg]
  rw [add_comm (g (-x n)) (g (x n))]

theorem comb_even (w x : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ)
    (hg : ∀ t, g (-t) = g t) :
    comb w x g N = ∑ n ∈ Finset.range N, 2 * w n * g (x n) := by
  unfold comb
  apply Finset.sum_congr rfl
  intro n hn
  rw [hg]
  ring

theorem comb_nonneg (w x : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ)
    (hw : ∀ n, 0 ≤ w n) (hg : ∀ t, 0 ≤ g t) :
    0 ≤ comb w x g N := by
  unfold comb
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg (hw n) (add_nonneg (hg _) (hg _))

theorem balance_half (S A W : ℝ) (h : S + A = W) (he : S = A) :
    S = W/2 ∧ A = W/2 := by
  constructor <;> linarith

#print axioms comb_reflection
#print axioms comb_even
#print axioms comb_nonneg
#print axioms balance_half
end QCAL.PrimeCombParity
