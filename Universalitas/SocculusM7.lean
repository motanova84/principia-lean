import Mathlib
/-! # M7 — Socculus
Autor del proyecto: José Manuel Mota Burruezo.
Extensión exacta del radicando 5 a 7. Distinta de Phi y del colector topológico M_7.
Candidato Lean pendiente de compilación. -/
noncomputable section
namespace QCAL.SocculusM7

def M7 : ℝ := (1 + Real.sqrt 7) / 2
def dualM7 : ℝ := (1 - Real.sqrt 7) / 2

theorem sqrt_seven_sq : (Real.sqrt 7)^2 = (7 : ℝ) :=
  Real.sq_sqrt (by norm_num)

theorem M7_pos : 0 < M7 := by
  unfold M7
  linarith [Real.sqrt_nonneg (7 : ℝ)]

theorem M7_gt_one : 1 < M7 := by
  unfold M7
  have hn := Real.sqrt_nonneg (7 : ℝ)
  by_contra! h
  have hs : Real.sqrt 7 ≤ 1 := by linarith
  have hm := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1 + Real.sqrt 7 by linarith)
  nlinarith only [hm, sqrt_seven_sq]

theorem M7_sq : M7^2 = M7 + 3/2 := by
  unfold M7
  nlinarith only [sqrt_seven_sq]

theorem M7_ne_zero : M7 ≠ 0 := ne_of_gt M7_pos

theorem M7_inv : M7⁻¹ = (2/3) * (M7 - 1) := by
  field_simp [M7_ne_zero] <;> nlinarith only [M7_sq]

theorem M7_reciprocity : M7 = 1 + (3/2) * M7⁻¹ := by
  rw [M7_inv]
  ring

theorem M7_dual_sum : M7 + dualM7 = 1 := by
  unfold M7 dualM7
  ring

theorem M7_dual_product : M7 * dualM7 = -(3/2) := by
  unfold M7 dualM7
  nlinarith only [sqrt_seven_sq]

theorem M7_dual_difference : M7 - dualM7 = Real.sqrt 7 := by
  unfold M7 dualM7
  ring

theorem M7_inv_sq : M7⁻¹^2 = (4/9) * (5/2 - M7) := by
  rw [M7_inv]
  nlinarith only [M7_sq]

#print axioms sqrt_seven_sq
#print axioms M7_pos
#print axioms M7_gt_one
#print axioms M7_sq
#print axioms M7_ne_zero
#print axioms M7_inv
#print axioms M7_reciprocity
#print axioms M7_dual_sum
#print axioms M7_dual_product
#print axioms M7_dual_difference
#print axioms M7_inv_sq

end QCAL.SocculusM7
