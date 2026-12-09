import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial; no compilada. -/
noncomputable section
namespace QCAL.OrthonormalityArchive
open BigOperators
theorem uniform_mass (N : ℕ) :
    (∑ _k ∈ Finset.range (N+1), (1 : ℝ)/((N : ℝ)+1)) = 1 := by
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp
#print axioms uniform_mass
end QCAL.OrthonormalityArchive
