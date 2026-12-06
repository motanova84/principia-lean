import Mathlib
open Matrix
namespace QCAL_Sylvester
section RectangularSylvester
variable {R : Type*} [CommRing R] {m k : Type*} [Fintype m] [Fintype k]
  [DecidableEq m] [DecidableEq k]
theorem det_one_add_mul_comm (X : Matrix m k R) (Y : Matrix k m R) :
    (1 + X * Y).det = (1 + Y * X).det := by
  let M : Matrix (m ⊕ k) (m ⊕ k) R := Matrix.fromBlocks 1 (-X) Y 1
  let U : Matrix (m ⊕ k) (m ⊕ k) R := Matrix.fromBlocks 1 X 0 1
  have h1 : U * M = Matrix.fromBlocks (1 + X * Y) 0 Y 1 := by
    simp [U, M, Matrix.fromBlocks_multiply]
  have h2 : M * U = Matrix.fromBlocks 1 0 Y (1 + Y * X) := by
    simp [U, M, Matrix.fromBlocks_multiply, add_comm]
  have hd1 : (U * M).det = (1 + X * Y).det := by
    rw [h1, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hd2 : (M * U).det = (1 + Y * X).det := by
    rw [h2, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  rw [Matrix.det_mul] at hd1 hd2
  calc
    _ = U.det * M.det := hd1.symm
    _ = M.det * U.det := mul_comm _ _
    _ = _ := hd2
end RectangularSylvester

def onesCol (k : ℕ) (R : Type*) [One R] : Matrix (Fin k) (Fin 1) R :=
  Matrix.of fun _ _ => 1
def onesRow (k : ℕ) (R : Type*) [One R] : Matrix (Fin 1) (Fin k) R :=
  Matrix.of fun _ _ => 1
def J_mat (k : ℕ) (R : Type*) [One R] : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun _ _ => 1
theorem J_eq_ones_mul_ones (k : ℕ) (R : Type*) [Semiring R] :
    J_mat k R = onesCol k R * onesRow k R := by
  ext i j
  simp [J_mat, onesCol, onesRow, mul_apply]
theorem det_nI_sub_J (n : ℚ) (hn : n ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    (n • (1 : Matrix (Fin k) (Fin k) ℚ) - J_mat k ℚ).det =
      n ^ (k - 1) * (n - (k : ℚ)) := by
  have h_fac : n • (1 : Matrix (Fin k) (Fin k) ℚ) - J_mat k ℚ =
      n • ((1 : Matrix (Fin k) (Fin k) ℚ) + ((-n⁻¹) • onesCol k ℚ) * onesRow k ℚ) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_neg, mul_inv_cancel₀ hn,
        neg_one_smul, ← J_eq_ones_mul_ones, sub_eq_add_neg]
  rw [h_fac, Matrix.det_smul, Fintype.card_fin]
  rw [det_one_add_mul_comm ((-n⁻¹) • onesCol k ℚ) (onesRow k ℚ)]
  have hs : ((1 : Matrix (Fin 1) (Fin 1) ℚ) + onesRow k ℚ * ((-n⁻¹) • onesCol k ℚ)).det =
      1 - (k : ℚ) * n⁻¹ := by
    rw [Matrix.det_unique]
    simp [onesRow, onesCol, mul_apply, Finset.sum_const, Fintype.card_fin] <;> ring
  rw [hs]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp [hn] <;> ring
theorem det_K7_laplacian_reduced :
    ((7 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) - J_mat 6 ℚ).det = 7 ^ 5 := by
  have h := det_nI_sub_J 7 (by norm_num) 6 (by norm_num)
  norm_num at h ⊢
  exact h
#print axioms det_one_add_mul_comm
#print axioms det_nI_sub_J
#print axioms det_K7_laplacian_reduced
end QCAL_Sylvester
