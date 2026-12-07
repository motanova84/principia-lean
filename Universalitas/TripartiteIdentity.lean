import Mathlib
namespace QCAL.TripartiteIdentity

-- Finite positive geometric realization; no assertion of the Weil identity.
def geometricForm (w : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, w j * ‖f j‖ ^ 2

theorem geometricForm_nonneg (w : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ)
    (hw : ∀ j, 0 ≤ w j) : 0 ≤ geometricForm w f N := by
  unfold geometricForm
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)

-- Exact equality to an independently defined arithmetic form is an obligation.
theorem arithmetic_bridge_conditional (W : ℝ) (w : ℕ → ℝ)
    (f : ℕ → ℂ) (N : ℕ) (hw : ∀ j, 0 ≤ w j)
    (bridge : W = geometricForm w f N) : 0 ≤ W := by
  rw [bridge]
  exact geometricForm_nonneg w f N hw

theorem tripartite_conditional (H W Q : ℝ)
    (hH : 0 ≤ H) (hHW : H = W) (hWQ : W = Q) :
    0 ≤ W ∧ 0 ≤ Q ∧ H = Q := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms geometricForm_nonneg
#print axioms arithmetic_bridge_conditional
#print axioms tripartite_conditional
end QCAL.TripartiteIdentity
