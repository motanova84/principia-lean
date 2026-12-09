import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial algebraica; no compilada. No constituye formalización de clausurabilidad ni del espectro esencial. -/
noncomputable section
namespace QCAL.SpectralisArchive
theorem eigenvalue_lower_bound (E c mass : ℝ) (hm : 0 < mass)
    (h : c * mass ≤ E * mass) : c ≤ E :=
  le_of_mul_le_mul_right h hm
theorem orthogonality_from_symmetry (x y : ℝ) (z : ℂ)
    (hne : x ≠ y) (h : (x : ℂ) * z = (y : ℂ) * z) : z = 0 := by
  have hd : (x : ℂ) - (y : ℂ) ≠ 0 := by
    intro he
    apply hne
    exact_mod_cast sub_eq_zero.mp he
  have hz : ((x : ℂ) - (y : ℂ)) * z = 0 := by
    rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left hd
#print axioms eigenvalue_lower_bound
#print axioms orthogonality_from_symmetry
end QCAL.SpectralisArchive
