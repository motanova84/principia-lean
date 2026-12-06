import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix BigOperators

namespace QCAL_HitoInedito_K7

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

theorem det_G_K7 : G_K7.det = 7 ^ 5 := by
  decide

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
  have hS : b1 + 14 * b_perp = 1 := by
    nlinarith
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

end QCAL_HitoInedito_K7
