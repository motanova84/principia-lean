import Mathlib

open Matrix BigOperators
namespace QCAL.Relatio.Projector

/-! Alternative structural certificate, independent of the explicit 15×15 basis.
The general complete-graph incidence counting theorem is not assumed proved here. -/

variable {k m : ℕ}

def ones (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun _ _ => 1

theorem gram_block_idempotent_general
    (n : ℚ) (C : Matrix (Fin k) (Fin m) ℚ)
    (h_lap : C * C.transpose = (n - 1) • (1 : Matrix (Fin k) (Fin k) ℚ) - ones k)
    (h_zero : ones k * C = 0) :
    (C.transpose * C) * (C.transpose * C) = (n - 1) • (C.transpose * C) := by
  calc
    _ = C.transpose * ((C * C.transpose) * C) := by simp only [Matrix.mul_assoc]
    _ = C.transpose * (((n - 1) • 1 - ones k) * C) := by rw [h_lap]
    _ = (n - 1) • (C.transpose * C) := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h_zero, sub_zero, Matrix.mul_smul]

theorem gram_inverse_of_square (n : ℚ) (hn : n ≠ 0)
    (A : Matrix (Fin m) (Fin m) ℚ)
    (hA : A * A = (n - 1) • A) :
    (1 + A) * (1 - n⁻¹ • A) = 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, hA, smul_smul]
  have hc : (1 : ℚ) - n⁻¹ - n⁻¹ * (n - 1) = 0 := by
    field_simp [hn] <;> ring
  calc
    _ = 1 + ((1 : ℚ) - n⁻¹ - n⁻¹ * (n - 1)) • A := by module
    _ = 1 := by rw [hc, zero_smul, add_zero]

theorem gram_inverse_formula_general
    (n : ℚ) (hn : n ≠ 0) (C : Matrix (Fin k) (Fin m) ℚ)
    (h_lap : C * C.transpose = (n - 1) • (1 : Matrix (Fin k) (Fin k) ℚ) - ones k)
    (h_zero : ones k * C = 0) :
    (1 + C.transpose * C) * (1 - n⁻¹ • (C.transpose * C)) = 1 :=
  gram_inverse_of_square n hn _ (gram_block_idempotent_general n C h_lap h_zero)

theorem projector_of_square (n : ℚ) (hn : n - 1 ≠ 0)
    (A : Matrix (Fin m) (Fin m) ℚ)
    (hA : A * A = (n - 1) • A) :
    ((n - 1)⁻¹ • A) * ((n - 1)⁻¹ • A) = (n - 1)⁻¹ • A := by
  rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, smul_smul]
  congr 1
  field_simp [hn]

#print axioms gram_block_idempotent_general
#print axioms gram_inverse_of_square
#print axioms gram_inverse_formula_general
#print axioms projector_of_square

end QCAL.Relatio.Projector
