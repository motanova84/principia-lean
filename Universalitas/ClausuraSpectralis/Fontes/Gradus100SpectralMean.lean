import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial; no compilada. -/
noncomputable section
namespace QCAL.SpectralMeanArchive
open BigOperators
def mean (N : ℕ) (g : ℕ → ℝ) :=
  (∑ k ∈ Finset.range (N+1), g k)/((N : ℝ)+1)
theorem mean_bounds (N : ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (ha : ∀ k ∈ Finset.range (N+1), a ≤ g k)
    (hb : ∀ k ∈ Finset.range (N+1), g k ≤ b) :
    a ≤ mean N g ∧ mean N g ≤ b := by
  have hp : 0 < (N : ℝ)+1 := by positivity
  unfold mean
  constructor
  · apply (le_div_iff₀ hp).mpr
    have h := Finset.sum_le_sum ha
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  · apply (div_le_iff₀ hp).mpr
    have h := Finset.sum_le_sum hb
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
#print axioms mean_bounds
end QCAL.SpectralMeanArchive
