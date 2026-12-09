import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.UnitatisPositividadWeil
open BigOperators
def formaWeilDiagonal {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, starRingEnd ℂ (c i) * c j * (if i = j then (1 : ℂ) else 0)
theorem formaWeilDiagonal_re_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → ℂ) :
    formaWeilDiagonal s c = ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ) ∧
    0 ≤ (formaWeilDiagonal s c).re := by
  have h_inner_sum : ∀ i ∈ s,
      (∑ j ∈ s, starRingEnd ℂ (c i) * c j * (if i = j then (1 : ℂ) else 0)) =
        ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro j _ hji
      simp [hji.symm]
    · intro h_not_mem
      exact False.elim (h_not_mem hi)
  have h_eq : formaWeilDiagonal s c = ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    unfold formaWeilDiagonal
    exact Finset.sum_congr rfl h_inner_sum
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  simp only [Complex.add_re, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (‖c i‖)
#print axioms formaWeilDiagonal_re_nonneg
end QCAL.UnitatisPositividadWeil
