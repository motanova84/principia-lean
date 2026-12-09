import Mathlib
namespace QCAL.Gradus087
open InnerProductSpace
abbrev L2 := lp (fun _ : ℕ => ℂ) 2
theorem weights_nonnegative (u : L2) (k : ℕ) : 0 ≤ ‖u k‖^2 := sq_nonneg _
-- Candidate; verify the lp API and real-part interchange during compilation.
theorem parseval (u : L2) : (∑' k : ℕ, ‖u k‖^2) = ‖u‖^2 := by
  have h := lp.inner_eq_tsum (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K] at h
  have hr := congrArg Complex.re h
  simpa [RCLike.inner_apply, Complex.mul_conj, Complex.sq_norm, mul_comm, Complex.re_tsum] using hr.symm
#print axioms weights_nonnegative
#print axioms parseval
end QCAL.Gradus087
