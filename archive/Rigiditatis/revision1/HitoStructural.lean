import Mathlib

open Matrix BigOperators
namespace QCAL.Relatio.StructuralK7

/-! Independent candidate from the recovered Hito. No determinant of order 15
is expanded. The original matrix certificates remain archived separately. -/

def pairs15 : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5) | 9 => (2, 3)
  | 10 => (2, 4) | 11 => (2, 5) | 12 => (3, 4) | 13 => (3, 5) | 14 => (4, 5)

def C6 : Matrix (Fin 6) (Fin 15) ℚ :=
  Matrix.of fun i p => if i = (pairs15 p).1 then 1 else if i = (pairs15 p).2 then -1 else 0

def J6 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun _ _ => 1

def A : Matrix (Fin 15) (Fin 15) ℚ := C6.transpose * C6
def G : Matrix (Fin 15) (Fin 15) ℚ := 1 + A
def dualG : Matrix (Fin 15) (Fin 15) ℚ := 1 - (1 / 7 : ℚ) • A

set_option maxHeartbeats 0 in
theorem laplacian : C6 * C6.transpose = (6 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) - J6 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, C6, J6, pairs15, Matrix.one_apply]

set_option maxHeartbeats 0 in
theorem zero_sum : J6 * C6 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, C6, J6, pairs15]

theorem A_sq : A * A = (6 : ℚ) • A := by
  calc
    _ = C6.transpose * ((C6 * C6.transpose) * C6) := by simp only [A, Matrix.mul_assoc]
    _ = C6.transpose * (((6 : ℚ) • 1 - J6) * C6) := by rw [laplacian]
    _ = (6 : ℚ) • A := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, zero_sum, sub_zero, Matrix.mul_smul]
      <;> rfl

theorem inverse_right : G * dualG = 1 := by
  unfold G dualG
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, A_sq, smul_smul]
  module

theorem inverse_left : dualG * G = 1 := by
  unfold G dualG
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, A_sq, smul_smul]
  module

/-! Sylvester: both products below are LOWER block triangular.
The identity is proved over a commutative ring without division. -/
theorem sylvester_rect {R : Type*} [CommRing R] {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (X : Matrix m k R) (Y : Matrix k m R) :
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

theorem det_reduce :
    G.det = ((1 : Matrix (Fin 6) (Fin 6) ℚ) + C6 * C6.transpose).det := by
  exact sylvester_rect C6.transpose C6

theorem det_reduce_laplacian :
    G.det = ((7 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) - J6).det := by
  rw [det_reduce, laplacian]
  congr 1
  module

def u : Matrix (Fin 6) (Fin 1) ℚ := Matrix.of fun _ _ => 1
def v : Matrix (Fin 1) (Fin 6) ℚ := Matrix.of fun _ _ => 1

theorem uv : u * v = J6 := by
  ext i j
  simp [u, v, J6, Matrix.mul_apply, Fin.sum_univ_succ]

theorem vu : v * u = (6 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u, v, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem rank_one_reduction :
    ((1 : Matrix (Fin 6) (Fin 6) ℚ) + u * ((-1 / 7 : ℚ) • v)).det =
    ((1 : Matrix (Fin 1) (Fin 1) ℚ) + ((-1 / 7 : ℚ) • v) * u).det := by
  exact sylvester_rect u ((-1 / 7 : ℚ) • v)

theorem det_G : G.det = 7 ^ 5 := by
  rw [det_reduce_laplacian]
  have hscale : (7 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) - J6 =
      (7 : ℚ) • (1 + u * ((-1 / 7 : ℚ) • v)) := by
    rw [Matrix.mul_smul, uv, smul_add, smul_smul]
    module
  rw [hscale, Matrix.det_smul, rank_one_reduction, Matrix.smul_mul, vu, smul_smul]
  norm_num [Matrix.det_fin_one, Matrix.one_apply]

/-! Same lexicographic coordinates and entries as the historical Gramian. -/
def G_explicit : Matrix (Fin 15) (Fin 15) ℚ :=
  Matrix.of fun p q =>
    let (a, b) := pairs15 p
    let (c, d) := pairs15 q
    if a = c ∧ b = d then 3
    else if a = c ∨ b = d then 1
    else if b = c ∨ a = d then -1
    else 0

private theorem gram_row_0 (j : Fin 15) : G 0 j = G_explicit 0 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_1 (j : Fin 15) : G 1 j = G_explicit 1 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_2 (j : Fin 15) : G 2 j = G_explicit 2 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_3 (j : Fin 15) : G 3 j = G_explicit 3 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_4 (j : Fin 15) : G 4 j = G_explicit 4 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_5 (j : Fin 15) : G 5 j = G_explicit 5 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_6 (j : Fin 15) : G 6 j = G_explicit 6 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_7 (j : Fin 15) : G 7 j = G_explicit 7 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_8 (j : Fin 15) : G 8 j = G_explicit 8 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_9 (j : Fin 15) : G 9 j = G_explicit 9 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_10 (j : Fin 15) : G 10 j = G_explicit 10 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_11 (j : Fin 15) : G 11 j = G_explicit 11 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_12 (j : Fin 15) : G 12 j = G_explicit 12 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_13 (j : Fin 15) : G 13 j = G_explicit 13 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

private theorem gram_row_14 (j : Fin 15) : G 14 j = G_explicit 14 j := by
  fin_cases j <;> norm_num [G, A, G_explicit, C6, pairs15, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem G_struct_eq_G_explicit : G = G_explicit := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact gram_row_0 j
  · exact gram_row_1 j
  · exact gram_row_2 j
  · exact gram_row_3 j
  · exact gram_row_4 j
  · exact gram_row_5 j
  · exact gram_row_6 j
  · exact gram_row_7 j
  · exact gram_row_8 j
  · exact gram_row_9 j
  · exact gram_row_10 j
  · exact gram_row_11 j
  · exact gram_row_12 j
  · exact gram_row_13 j
  · exact gram_row_14 j

def P : Matrix (Fin 15) (Fin 15) ℚ := (1 / 6 : ℚ) • A

theorem projector_idempotent : P * P = P := by
  unfold P
  rw [Matrix.smul_mul, Matrix.mul_smul, A_sq, smul_smul, smul_smul]
  norm_num

theorem projector_symmetric : P.transpose = P := by
  simp [P, A, Matrix.transpose_mul]

theorem gram_decomposition : G = 1 + (6 : ℚ) • P := by
  simp [G, P, smul_smul]

theorem dual_decomposition : dualG = 1 - (6 / 7 : ℚ) • P := by
  simp [dualG, P, smul_smul] <;> norm_num

theorem det_explicit : G_explicit.det = 7 ^ 5 := by
  rw [← G_struct_eq_G_explicit, det_G]

theorem det_dual : dualG.det = 1 / (7 ^ 5) := by
  have h := congrArg Matrix.det inverse_right
  rw [Matrix.det_mul, Matrix.det_one, det_G] at h
  norm_num at h ⊢
  linarith

theorem det_deformed (d : Fin 15 → ℚ) :
    (Matrix.diagonal d * G * Matrix.diagonal d).det =
      (7 ^ 5 : ℚ) * (∏ j : Fin 15, d j) ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_G]
  ring

def b_star (j : Fin 15) : ℚ := if j = 0 then 2 else -(1 / 14)

theorem b_star_uniqueness (b1 b_perp : ℚ)
    (h_confine : 2 * b1 = 4)
    (h_critical : ((b1 + 14 * b_perp) ^ 2) / 4 = 1 / 4)
    (h_orient : b1 + 14 * b_perp > 0) :
    b1 = 2 ∧ b_perp = -(1 / 14) := by
  have hb1 : b1 = 2 := by linarith
  have hS_sq : (b1 + 14 * b_perp) ^ 2 = 1 := by linarith
  have hp : (b1 + 14 * b_perp - 1) * (b1 + 14 * b_perp + 1) = 0 := by
    nlinarith [hS_sq]
  have hS : b1 + 14 * b_perp = 1 := by
    rcases mul_eq_zero.mp hp with h | h <;> linarith
  exact ⟨hb1, by linarith⟩

theorem b_star_trace : (∑ j : Fin 15, b_star j) = 1 := by
  norm_num [b_star, Fin.sum_univ_succ]

theorem discriminant_sectors_count :
    Fintype.card (Fin 5 → ZMod 7) = 7 ^ 5 := by
  simp [Fintype.card_fun, ZMod.card]

#print axioms laplacian
#print axioms zero_sum
#print axioms A_sq
#print axioms inverse_right
#print axioms inverse_left
#print axioms det_reduce
#print axioms det_G
#print axioms sylvester_rect
#print axioms G_struct_eq_G_explicit
#print axioms projector_idempotent
#print axioms projector_symmetric
#print axioms gram_decomposition
#print axioms dual_decomposition
#print axioms det_explicit
#print axioms det_dual
#print axioms det_deformed
#print axioms b_star_uniqueness
#print axioms b_star_trace
#print axioms discriminant_sectors_count
end QCAL.Relatio.StructuralK7
