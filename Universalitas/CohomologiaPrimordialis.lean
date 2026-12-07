import Mathlib
namespace QCAL.CohomologiaPrimordialis
def supertrace3 (a b c : ℝ) : ℝ := a-b+c
theorem cancellation (h0 h1 h2 b1 b2 : ℝ) :
    supertrace3 (h0+b1) (b1+h1+b2) (b2+h2) =
      supertrace3 h0 h1 h2 := by
  unfold supertrace3
  ring
theorem torus_euler : supertrace3 1 2 1 = 0 := by
  norm_num [supertrace3]
theorem exterior_balance : (1 : ℕ)+3=3+1 := by norm_num
theorem supertrace_not_positive :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a-b < 0 := by
  exact ⟨0,1,by norm_num,by norm_num,by norm_num⟩
#print axioms cancellation
#print axioms torus_euler
#print axioms exterior_balance
#print axioms supertrace_not_positive
end QCAL.CohomologiaPrimordialis
