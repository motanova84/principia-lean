import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial algebraica; no compilada. No constituye formalización de clausurabilidad ni del espectro esencial. -/
noncomputable section
namespace QCAL.StructuraPotentiae
def potencial (A v : ℝ) : ℝ := 1/4 + A * Real.exp v
theorem potencial_desplazado (A v : ℝ) : potencial A v - 1/4 = A * Real.exp v := by
  unfold potencial
  ring
theorem potencial_ge_umbral (A v : ℝ) (hA : 0 ≤ A) : 1/4 ≤ potencial A v := by
  unfold potencial
  linarith [mul_nonneg hA (Real.exp_pos v).le]
theorem potencial_gt_umbral (A v : ℝ) (hA : 0 < A) : 1/4 < potencial A v := by
  unfold potencial
  linarith [mul_pos hA (Real.exp_pos v)]
theorem modo_nulo (v : ℝ) : potencial 0 v = 1/4 := by simp [potencial]
theorem igualdad_umbral_iff (A v : ℝ) : potencial A v = 1/4 ↔ A = 0 := by
  constructor
  · intro h
    have hz : A * Real.exp v = 0 := by
      unfold potencial at h
      linarith
    exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt (Real.exp_pos v))
  · intro h
    subst A
    exact modo_nulo v
theorem potencial_strictMono (A : ℝ) (hA : 0 < A) : StrictMono (potencial A) := by
  intro x y hxy
  unfold potencial
  have hm := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hxy) hA
  linarith
#print axioms potencial_desplazado
#print axioms potencial_ge_umbral
#print axioms potencial_gt_umbral
#print axioms modo_nulo
#print axioms igualdad_umbral_iff
#print axioms potencial_strictMono
end QCAL.StructuraPotentiae
