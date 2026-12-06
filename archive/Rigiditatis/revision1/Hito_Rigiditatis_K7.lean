import Mathlib
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix BigOperators

namespace QCAL_Rigiditatis_Candidate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## Parte 1: Gramiano exacto de K_7 y determinante 7^5 -/

def pairs15 : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5) | 9 => (2, 3)
  | 10 => (2, 4) | 11 => (2, 5) | 12 => (3, 4) | 13 => (3, 5) | 14 => (4, 5)

def G_K7 : Matrix (Fin 15) (Fin 15) ℚ :=
  Matrix.of fun p q =>
    let (a, b) := pairs15 p
    let (c, d) := pairs15 q
    if a = c ∧ b = d then 3
    else if a = c ∨ b = d then 1
    else if b = c ∨ a = d then -1
    else 0

def basisQ : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1;
    -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 2, 1, 1, 1;
    0, -1, 0, 0, -1, 0, 0, 1, 1, 0, 1, 1, 2, 1, 1;
    0, 0, -1, 0, 0, -1, 0, -1, 0, 1, 1, 1, 1, 2, 1;
    0, 0, 0, -1, 0, 0, -1, 0, -1, -1, 1, 1, 1, 1, 2;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 1]

def basisQinv : Matrix (Fin 15) (Fin 15) ℚ :=
  !![(1 / 6), (-1 / 6), 0, 0, 0, (2 / 3), (-1 / 6), (-1 / 6), (-1 / 6), (1 / 6), (1 / 6), (1 / 6), 0, 0, 0;
    (1 / 6), 0, (-1 / 6), 0, 0, (-1 / 6), (2 / 3), (-1 / 6), (-1 / 6), (-1 / 6), 0, 0, (1 / 6), (1 / 6), 0;
    (1 / 6), 0, 0, (-1 / 6), 0, (-1 / 6), (-1 / 6), (2 / 3), (-1 / 6), 0, (-1 / 6), 0, (-1 / 6), 0, (1 / 6);
    (1 / 6), 0, 0, 0, (-1 / 6), (-1 / 6), (-1 / 6), (-1 / 6), (2 / 3), 0, 0, (-1 / 6), 0, (-1 / 6), (-1 / 6);
    0, (1 / 6), (-1 / 6), 0, 0, (1 / 6), (-1 / 6), 0, 0, (2 / 3), (-1 / 6), (-1 / 6), (1 / 6), (1 / 6), 0;
    0, (1 / 6), 0, (-1 / 6), 0, (1 / 6), 0, (-1 / 6), 0, (-1 / 6), (2 / 3), (-1 / 6), (-1 / 6), 0, (1 / 6);
    0, (1 / 6), 0, 0, (-1 / 6), (1 / 6), 0, 0, (-1 / 6), (-1 / 6), (-1 / 6), (2 / 3), 0, (-1 / 6), (-1 / 6);
    0, 0, (1 / 6), (-1 / 6), 0, 0, (1 / 6), (-1 / 6), 0, (1 / 6), (-1 / 6), 0, (2 / 3), (-1 / 6), (1 / 6);
    0, 0, (1 / 6), 0, (-1 / 6), 0, (1 / 6), 0, (-1 / 6), (1 / 6), 0, (-1 / 6), (-1 / 6), (2 / 3), (-1 / 6);
    0, 0, 0, (1 / 6), (-1 / 6), 0, 0, (1 / 6), (-1 / 6), 0, (1 / 6), (-1 / 6), (1 / 6), (-1 / 6), (2 / 3);
    (1 / 6), 0, 0, 0, 0, (-1 / 6), (-1 / 6), (-1 / 6), (-1 / 6), 0, 0, 0, 0, 0, 0;
    0, (1 / 6), 0, 0, 0, (1 / 6), 0, 0, 0, (-1 / 6), (-1 / 6), (-1 / 6), 0, 0, 0;
    0, 0, (1 / 6), 0, 0, 0, (1 / 6), 0, 0, (1 / 6), 0, 0, (-1 / 6), (-1 / 6), 0;
    0, 0, 0, (1 / 6), 0, 0, 0, (1 / 6), 0, 0, (1 / 6), 0, (1 / 6), 0, (-1 / 6);
    0, 0, 0, 0, (1 / 6), 0, 0, 0, (1 / 6), 0, 0, (1 / 6), 0, (1 / 6), (1 / 6)]

def dualG : Matrix (Fin 15) (Fin 15) ℚ :=
  !![(5 / 7), (-1 / 7), (-1 / 7), (-1 / 7), (-1 / 7), (1 / 7), (1 / 7), (1 / 7), (1 / 7), 0, 0, 0, 0, 0, 0;
    (-1 / 7), (5 / 7), (-1 / 7), (-1 / 7), (-1 / 7), (-1 / 7), 0, 0, 0, (1 / 7), (1 / 7), (1 / 7), 0, 0, 0;
    (-1 / 7), (-1 / 7), (5 / 7), (-1 / 7), (-1 / 7), 0, (-1 / 7), 0, 0, (-1 / 7), 0, 0, (1 / 7), (1 / 7), 0;
    (-1 / 7), (-1 / 7), (-1 / 7), (5 / 7), (-1 / 7), 0, 0, (-1 / 7), 0, 0, (-1 / 7), 0, (-1 / 7), 0, (1 / 7);
    (-1 / 7), (-1 / 7), (-1 / 7), (-1 / 7), (5 / 7), 0, 0, 0, (-1 / 7), 0, 0, (-1 / 7), 0, (-1 / 7), (-1 / 7);
    (1 / 7), (-1 / 7), 0, 0, 0, (5 / 7), (-1 / 7), (-1 / 7), (-1 / 7), (1 / 7), (1 / 7), (1 / 7), 0, 0, 0;
    (1 / 7), 0, (-1 / 7), 0, 0, (-1 / 7), (5 / 7), (-1 / 7), (-1 / 7), (-1 / 7), 0, 0, (1 / 7), (1 / 7), 0;
    (1 / 7), 0, 0, (-1 / 7), 0, (-1 / 7), (-1 / 7), (5 / 7), (-1 / 7), 0, (-1 / 7), 0, (-1 / 7), 0, (1 / 7);
    (1 / 7), 0, 0, 0, (-1 / 7), (-1 / 7), (-1 / 7), (-1 / 7), (5 / 7), 0, 0, (-1 / 7), 0, (-1 / 7), (-1 / 7);
    0, (1 / 7), (-1 / 7), 0, 0, (1 / 7), (-1 / 7), 0, 0, (5 / 7), (-1 / 7), (-1 / 7), (1 / 7), (1 / 7), 0;
    0, (1 / 7), 0, (-1 / 7), 0, (1 / 7), 0, (-1 / 7), 0, (-1 / 7), (5 / 7), (-1 / 7), (-1 / 7), 0, (1 / 7);
    0, (1 / 7), 0, 0, (-1 / 7), (1 / 7), 0, 0, (-1 / 7), (-1 / 7), (-1 / 7), (5 / 7), 0, (-1 / 7), (-1 / 7);
    0, 0, (1 / 7), (-1 / 7), 0, 0, (1 / 7), (-1 / 7), 0, (1 / 7), (-1 / 7), 0, (5 / 7), (-1 / 7), (1 / 7);
    0, 0, (1 / 7), 0, (-1 / 7), 0, (1 / 7), 0, (-1 / 7), (1 / 7), 0, (-1 / 7), (-1 / 7), (5 / 7), (-1 / 7);
    0, 0, 0, (1 / 7), (-1 / 7), 0, 0, (1 / 7), (-1 / 7), 0, (1 / 7), (-1 / 7), (1 / 7), (-1 / 7), (5 / 7)]

def eigenDiag : Matrix (Fin 15) (Fin 15) ℚ :=
  Matrix.diagonal (fun i => if i.val < 10 then 1 else 7)

-- Certificados de tamaño fijo: no se desarrolla el determinante de orden 15.
theorem eigenbasis_certificate : G_K7 * basisQ = basisQ * eigenDiag := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, G_K7, pairs15, basisQ, basisQinv, dualG, eigenDiag, Matrix.diagonal, Matrix.one_apply]

theorem inverse_basis_certificate : basisQ * basisQinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, G_K7, pairs15, basisQ, basisQinv, dualG, eigenDiag, Matrix.diagonal, Matrix.one_apply]

theorem dual_inverse_certificate : G_K7 * dualG = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, G_K7, pairs15, basisQ, basisQinv, dualG, eigenDiag, Matrix.diagonal, Matrix.one_apply]

theorem det_G_K7 : G_K7.det = 7 ^ 5 := by
  have hq := congrArg Matrix.det inverse_basis_certificate
  rw [Matrix.det_mul, Matrix.det_one] at hq
  have hn : basisQ.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq
    norm_num at hq
  have he := congrArg Matrix.det eigenbasis_certificate
  rw [Matrix.det_mul, Matrix.det_mul] at he
  have hd : eigenDiag.det = 7 ^ 5 := by
    rw [eigenDiag, Matrix.det_diagonal]
    decide
  rw [hd, mul_comm basisQ.det (7 ^ 5)] at he
  have hz : (G_K7.det - 7 ^ 5) * basisQ.det = 0 := by
    rw [sub_mul, he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

theorem det_dualG : dualG.det = 1 / (7 ^ 5) := by
  have h := congrArg Matrix.det dual_inverse_certificate
  rw [Matrix.det_mul, Matrix.det_one, det_G_K7] at h
  norm_num at h ⊢
  linarith


/-! ## Parte 2: Cuantización única del vector anisotrópico compensado b* ∈ ℚ^15 -/

def b_star (j : Fin 15) : ℚ :=
  if j = 0 then 2 else - (1 / 14)

theorem b_star_uniqueness (b1 b_perp : ℚ)
    (h_confine : 2 * b1 = 4)
    (h_critical : ((b1 + 14 * b_perp) ^ 2) / 4 = 1 / 4)
    (h_orient : b1 + 14 * b_perp > 0) :
    b1 = 2 ∧ b_perp = - (1 / 14) := by
  have hb1 : b1 = 2 := by linarith
  have hS_sq : (b1 + 14 * b_perp) ^ 2 = 1 := by linarith
  have hp : (b1 + 14 * b_perp - 1) * (b1 + 14 * b_perp + 1) = 0 := by
    nlinarith [hS_sq]
  have hS : b1 + 14 * b_perp = 1 := by
    rcases mul_eq_zero.mp hp with h | h <;> linarith
  have hbp : b_perp = - (1 / 14) := by linarith
  exact ⟨hb1, hbp⟩

theorem b_star_sum_eq_one : (∑ j : Fin 15, b_star j) = 1 := by
  decide

/-! ## Parte 3: Determinante de la métrica deformada D * G_K7 * D -/

theorem det_deformed_metric (d : Fin 15 → ℚ) :
    (Matrix.diagonal d * G_K7 * Matrix.diagonal d).det = (∏ j : Fin 15, d j) ^ 2 * (7 ^ 5) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_G_K7]
  ring

/-! ## Parte 4: Ley de cuarto orden en el grupo discriminante U ≃ (ZMod 7)^5 -/
-- Para todo vector y ∈ (ZMod 7)^5, su doble inversión bajo F_U^2 equivale a y ↦ -y,
-- y por tanto F_U^4 equivale a la identidad y ↦ -(-y) = y.
theorem fourier_fourth_power_involution (y : Fin 5 → ZMod 7) :
    (fun i => - (- y i)) = y := by
  ext i
  exact neg_neg (y i)

-- Conteo exacto de los 16807 sectores del grupo discriminante
theorem discriminant_sectors_count :
    Fintype.card (Fin 5 → ZMod 7) = 16807 := by
  decide

theorem det_deformed_dual_metric (d : Fin 15 → ℚ) :
    (Matrix.diagonal d * dualG * Matrix.diagonal d).det = (∏ j : Fin 15, d j) ^ 2 / (7 ^ 5) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_dualG]
  ring

-- Este lema de doble negación no representa una transformada de Fourier.
-- La construcción matricial y su ortogonalidad se desarrollan en Fourier7.lean.
#print axioms det_G_K7
#print axioms det_dualG
#print axioms b_star_uniqueness
#print axioms b_star_sum_eq_one
#print axioms det_deformed_metric
#print axioms det_deformed_dual_metric
#print axioms discriminant_sectors_count

end QCAL_Rigiditatis_Candidate
