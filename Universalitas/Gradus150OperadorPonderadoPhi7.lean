import Mathlib
import Universalitas.Gradus149MatrizRelacionalK7
/-! II.150 — José Manuel Mota Burruezo. Adaptación modular del original.
Compilación pendiente. -/
noncomputable section
namespace QCAL.OperadorPonderadoPhi7
open BigOperators
abbrev opK7 := QCAL.MatrizRelacionalK7.opK7
def opK7_ponderado (w : ℝ) (x : Fin 7 → ℝ) (i : Fin 7) : ℝ := w * opK7 x i
theorem ponderado_nucleo_y_suma_cero (w μ : ℝ) (x : Fin 7 → ℝ) :
    (∀ i : Fin 7, opK7_ponderado w (fun _ => μ) i = 0) ∧
    (∑ i : Fin 7, opK7_ponderado w x i) = 0 := by
  constructor
  · intro i
    simp [opK7_ponderado, QCAL.MatrizRelacionalK7.opK7_uniforme_cero]
  · unfold opK7_ponderado
    rw [← Finset.mul_sum, QCAL.MatrizRelacionalK7.opK7_suma_cero, mul_zero]
theorem ponderado_forma_cuadratica_positiva (w : ℝ) (hw : 0 ≤ w) (x : Fin 7 → ℝ) :
    0 ≤ (∑ i : Fin 7, x i * opK7_ponderado w x i) := by
  have hf : (∑ i : Fin 7, x i * opK7_ponderado w x i) =
      w * (∑ i : Fin 7, x i * opK7 x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold opK7_ponderado
    ring
  rw [hf]
  exact mul_nonneg hw (QCAL.MatrizRelacionalK7.opK7_forma_cuadratica_positiva x).2
#print axioms ponderado_nucleo_y_suma_cero
#print axioms ponderado_forma_cuadratica_positiva
end QCAL.OperadorPonderadoPhi7
