import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial; no compilada. -/
noncomputable section
namespace QCAL.CrossCorrelationArchive
open BigOperators
theorem finite_tail_bound {ι : Type*} (S : Finset ι) (c m : ι → ℂ)
    (hm : ∀ i ∈ S, ‖m i‖ ≤ 1) :
    ‖∑ i ∈ S, c i * m i‖ ≤ ∑ i ∈ S, ‖c i‖ := by
  calc
    _ ≤ ∑ i ∈ S, ‖c i * m i‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left (hm i hi) (norm_nonneg (c i))
theorem cancellation_counterexample :
    ‖(1 : ℂ) + (-1)‖ < ‖(1 : ℂ)‖ + ‖(-1 : ℂ)‖ := by simp
#print axioms finite_tail_bound
#print axioms cancellation_counterexample
end QCAL.CrossCorrelationArchive
