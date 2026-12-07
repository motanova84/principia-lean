import Mathlib
namespace QCAL.MonodromiaAdelica
def exteriorSupertrace (q : ℝ) : ℝ := 1 - 2*q + q^2
def hyperbolicWeight (q : ℝ) : ℝ := q / (1-q)^2
theorem exterior_factorization (q : ℝ) :
    exteriorSupertrace q = (1-q)^2 := by
  unfold exteriorSupertrace
  ring
theorem orbital_cancellation (q : ℝ) (hq : q ≠ 1) :
    hyperbolicWeight q * exteriorSupertrace q = q := by
  rw [exterior_factorization]
  unfold hyperbolicWeight
  have hn : 1-q ≠ 0 := by
    intro h
    apply hq
    linarith
  field_simp [hn]
theorem primitive_orbital_weight (L q : ℝ) (hq : q ≠ 1) :
    L * (hyperbolicWeight q * exteriorSupertrace q) = L*q := by
  rw [orbital_cancellation q hq]
theorem monodromy_reciprocity (q : ℝ) (hq : q ≠ 0) :
    q*q*q⁻¹*q⁻¹ = 1 := by
  field_simp [hq]
theorem restored_weight_nonneg (L q : ℝ) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (hne : q ≠ 1) :
    0 ≤ L * (hyperbolicWeight q * exteriorSupertrace q) := by
  rw [orbital_cancellation q hne]
  exact mul_nonneg hL hq
#print axioms exterior_factorization
#print axioms orbital_cancellation
#print axioms primitive_orbital_weight
#print axioms monodromy_reciprocity
#print axioms restored_weight_nonneg
end QCAL.MonodromiaAdelica
