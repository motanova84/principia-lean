import Mathlib

/-! Certificados algebraicos de la reducción radial.
No se afirma aquí la existencia ni la asintótica de K de Bessel.
Esas proposiciones analíticas se demuestran en el manuscrito. -/
namespace QCAL_ReductioAnalytica_Candidate
open Matrix BigOperators

theorem radial_bessel_chain (x tau f fp fpp : ℝ)
    (h : x^2 * fpp + x * fp - (x^2 - tau^2 / 4) * f = 0) :
    -4 * x^2 * fpp - 4 * x * fp + 4 * x^2 * f = tau^2 * f := by
  linear_combination -4 * h

-- Congruencia determinantal general, válida también sobre ℝ.
theorem det_congruence {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (Matrix.diagonal d * g * Matrix.diagonal d).det = g.det * (∏ i : Fin n, d i)^2 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring

-- La traza positiva fija la elección de orientación, no el exponente radial.
theorem compensation_trace (b : ℝ) :
    (2 + 14*b = 1) ↔ b = -(1/14) := by
  constructor <;> intro h <;> linarith

-- La condición de traza no basta si el complemento tiene tres bloques.
theorem stabilizer_counterfamily (eps : ℝ) :
    2 + 4 * (-(1/14) + eps) + 4 * (-(1/14) - eps) + 6 * (-(1/14)) = 1 := by
  ring

#print axioms radial_bessel_chain
#print axioms det_congruence
#print axioms compensation_trace
#print axioms stabilizer_counterfamily
end QCAL_ReductioAnalytica_Candidate
