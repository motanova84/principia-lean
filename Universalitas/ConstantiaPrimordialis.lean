import Mathlib

/-!
# Constantia Primordialis
Autor del proyecto: José Manuel Mota Burruezo — QCAL.
Definición exacta de Phi, independiente del nombre de la constante en Mathlib.
Candidato a certificación; no presupone identidades áureas.
-/

noncomputable section
namespace QCAL.ConstantiaPrimordialis

def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt_five_sq : (Real.sqrt 5)^2 = (5 : ℝ) :=
  Real.sq_sqrt (by norm_num)

theorem phi_pos : 0 < phi := by
  unfold phi
  have h := Real.sqrt_nonneg (5 : ℝ)
  linarith

theorem phi_gt_one : 1 < phi := by
  unfold phi
  have hs := sqrt_five_sq
  have hn := Real.sqrt_nonneg (5 : ℝ)
  by_contra! h
  have hle : Real.sqrt 5 ≤ 1 := by linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1 + Real.sqrt 5 by linarith)
  nlinarith only [hmul, hs]

theorem phi_sq : phi^2 = phi + 1 := by
  unfold phi
  nlinarith only [sqrt_five_sq]

theorem phi_ne_zero : phi ≠ 0 := ne_of_gt phi_pos

theorem phi_inv : phi⁻¹ = phi - 1 := by
  field_simp [phi_ne_zero]
  nlinarith only [phi_sq]

theorem phi_inv_sq : phi⁻¹^2 = 2 - phi := by
  rw [phi_inv]
  nlinarith only [phi_sq]

theorem phi_dual_sum : phi + phi⁻¹ = Real.sqrt 5 := by
  rw [phi_inv]
  unfold phi
  ring

#print axioms sqrt_five_sq
#print axioms phi_pos
#print axioms phi_gt_one
#print axioms phi_sq
#print axioms phi_ne_zero
#print axioms phi_inv
#print axioms phi_inv_sq
#print axioms phi_dual_sum

end QCAL.ConstantiaPrimordialis
