import Mathlib
/-! GRADUS II.145 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.DisipacionDesalineacionProyectiva
theorem potencia_disipativa_cero_iff (d : ℝ) :
    0 ≤ d ^ 2 ∧ (d ^ 2 = 0 ↔ d = 0) := by
  refine ⟨sq_nonneg d, ?_⟩
  exact sq_eq_zero_iff
theorem potencia_disipativa_monotona (d_bajo d_alto : ℝ)
    (h_abs : |d_bajo| ≤ |d_alto|) :
    d_bajo ^ 2 ≤ d_alto ^ 2 := by
  have h1 : |d_bajo| * |d_bajo| ≤ |d_alto| * |d_alto| :=
    mul_self_le_mul_self (abs_nonneg d_bajo) h_abs
  have hb : |d_bajo| * |d_bajo| = d_bajo ^ 2 := by
    rw [← sq_abs, sq]
  have ha : |d_alto| * |d_alto| = d_alto ^ 2 := by
    rw [← sq_abs, sq]
  linarith
#print axioms potencia_disipativa_cero_iff
#print axioms potencia_disipativa_monotona
end QCAL.DisipacionDesalineacionProyectiva
