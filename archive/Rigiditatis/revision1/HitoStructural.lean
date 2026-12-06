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
      rfl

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

theorem det_reduce :
    G.det = ((1 : Matrix (Fin 6) (Fin 6) ℚ) + C6 * C6.transpose).det := by
  unfold G A
  exact?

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
  exact?

theorem det_G : G.det = 7 ^ 5 := by
  rw [det_reduce_laplacian]
  have hscale : (7 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) - J6 =
      (7 : ℚ) • (1 + u * ((-1 / 7 : ℚ) • v)) := by
    rw [Matrix.mul_smul, uv, smul_add, smul_smul]
    module
  rw [hscale, Matrix.det_smul, rank_one_reduction, Matrix.smul_mul, vu, smul_smul]
  norm_num [Matrix.det_fin_one, Matrix.one_apply]

#print axioms laplacian
#print axioms zero_sum
#print axioms A_sq
#print axioms inverse_right
#print axioms inverse_left
#print axioms det_reduce
#print axioms det_G
end QCAL.Relatio.StructuralK7
