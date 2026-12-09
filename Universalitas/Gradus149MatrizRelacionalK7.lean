import Mathlib
/-! II.149 — José Manuel Mota Burruezo. Adaptación de las pruebas aportadas:
se sustituye la expansión auxiliar h_split y la suma erase por delta de Kronecker.
Compilación pendiente. -/
noncomputable section
namespace QCAL.MatrizRelacionalK7
open BigOperators
def matK7 (i j : Fin 7) : ℝ := if i = j then 6 else -1
def opK7 (x : Fin 7 → ℝ) (i : Fin 7) : ℝ := ∑ j : Fin 7, matK7 i j * x j
lemma opK7_eq_seven_sub_sum (x : Fin 7 → ℝ) (i : Fin 7) :
    opK7 x i = 7 * x i - ∑ j : Fin 7, x j := by
  classical
  unfold opK7
  have ht : ∀ j : Fin 7, matK7 i j * x j = (if j = i then 7 * x i else 0) - x j := by
    intro j
    by_cases h : j = i
    · subst j
      simp [matK7] <;> ring
    · simp [matK7, h, Ne.symm h]
  simp_rw [ht, Finset.sum_sub_distrib]
  simp
theorem opK7_uniforme_cero (μ : ℝ) (i : Fin 7) :
    opK7 (fun _ => μ) i = 0 := by
  rw [opK7_eq_seven_sub_sum]
  simp [nsmul_eq_mul] <;> ring
theorem opK7_suma_cero (x : Fin 7 → ℝ) :
    (∑ i : Fin 7, opK7 x i) = 0 := by
  simp_rw [opK7_eq_seven_sub_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring
theorem opK7_forma_cuadratica_positiva (x : Fin 7 → ℝ) :
    (∑ i : Fin 7, x i * opK7 x i) =
      (1 / 2 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, (x i - x j)^2) ∧
    0 ≤ (∑ i : Fin 7, x i * opK7 x i) := by
  have h_inner : ∀ i : Fin 7,
      (∑ j : Fin 7, (x i - x j)^2) =
      7 * (x i)^2 - 2 * x i * (∑ j : Fin 7, x j) + ∑ j : Fin 7, (x j)^2 := by
    intro i
    have ht : ∀ j : Fin 7, (x i - x j)^2 = (x i)^2 - (2*x i)*x j + (x j)^2 := by
      intro j
      ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul] <;> ring
  have h_quad :
      (∑ i : Fin 7, x i * opK7 x i) =
        (1 / 2 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, (x i - x j)^2) := by
    have ht : ∀ i : Fin 7, x i * opK7 x i = 7 * (x i)^2 - x i * (∑ j : Fin 7, x j) := by
      intro i
      rw [opK7_eq_seven_sub_sum]
      ring
    simp_rw [ht, h_inner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp [nsmul_eq_mul] <;> ring
  refine ⟨h_quad, ?_⟩
  rw [h_quad]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
#print axioms opK7_eq_seven_sub_sum
#print axioms opK7_uniforme_cero
#print axioms opK7_suma_cero
#print axioms opK7_forma_cuadratica_positiva
end QCAL.MatrizRelacionalK7
