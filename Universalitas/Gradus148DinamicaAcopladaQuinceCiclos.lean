import Mathlib
/-! GRADUS II.148. Autor: José Manuel Mota Burruezo.
Restitución adaptada del código aportado. Compilación pendiente.
La contracción por componente es hipótesis, no consecuencia de la matriz. -/
noncomputable section
namespace QCAL.DinamicaAcopladaQuinceCiclos
open BigOperators
theorem equilibrio_uniforme_quince_ciclos (M : Fin 15 → Fin 15 → ℝ) (μ : ℝ)
    (h_fila_cero : ∀ c : Fin 15, ∑ d : Fin 15, M c d = 0) :
    ∀ c : Fin 15, (∑ d : Fin 15, M c d * μ) = 0 := by
  intro c
  rw [← Finset.sum_mul, h_fila_cero c, zero_mul]
theorem absorcion_cuadratica_quince_ciclos (x_sig x_act : Fin 15 → ℝ) (r : ℝ)
    (hr_nn : 0 ≤ r) (hr_le_one : r ≤ 1)
    (h_contr : ∀ c : Fin 15, |x_sig c| ≤ r * |x_act c|) :
    (∑ c : Fin 15, (x_sig c)^2) ≤ r^2 * (∑ c : Fin 15, (x_act c)^2) ∧
    (∑ c : Fin 15, (x_sig c)^2) ≤ (∑ c : Fin 15, (x_act c)^2) := by
  have hc : ∀ c : Fin 15, (x_sig c)^2 ≤ r^2 * (x_act c)^2 := by
    intro c
    calc
      (x_sig c)^2 = |x_sig c|^2 := (sq_abs _).symm
      _ ≤ (r * |x_act c|)^2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) (h_contr c) 2
      _ = r^2 * (x_act c)^2 := by rw [mul_pow, sq_abs]
  have hs : (∑ c : Fin 15, (x_sig c)^2) ≤ r^2 * (∑ c : Fin 15, (x_act c)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hc c
  have hr : r^2 ≤ 1 := by nlinarith [mul_nonneg hr_nn (sub_nonneg.mpr hr_le_one)]
  have hn : 0 ≤ ∑ c : Fin 15, (x_act c)^2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  exact ⟨hs, hs.trans (by simpa using mul_le_mul_of_nonneg_right hr hn)⟩
#print axioms equilibrio_uniforme_quince_ciclos
#print axioms absorcion_cuadratica_quince_ciclos
end QCAL.DinamicaAcopladaQuinceCiclos
