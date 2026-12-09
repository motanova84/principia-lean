import Mathlib
noncomputable section
namespace QCAL.Gradus079
open InnerProductSpace
abbrev L2 := lp (fun _ : ℕ => ℂ) 2
def c (a : ℝ) : ℂ := ((a : ℂ) - Complex.I) / ((a : ℂ) + Complex.I)
def ci (a : ℝ) : ℂ := ((a : ℂ) + Complex.I) / ((a : ℂ) - Complex.I)
lemma denominators (a : ℝ) : ((a : ℂ) + Complex.I ≠ 0) ∧ ((a : ℂ) - Complex.I ≠ 0) := by
  constructor <;> intro h <;> have hh := congrArg Complex.im h <;> simp at hh
lemma inv_factor (a : ℝ) : c a * ci a = 1 := by
  unfold c ci
  field_simp [(denominators a).1, (denominators a).2]
lemma conj_factor (a : ℝ) : starRingEnd ℂ (c a) = ci a := by
  simp [c, ci, map_div₀, sub_eq_add_neg]
lemma norm_factor (a : ℝ) : ‖c a‖ = 1 := by
  unfold c
  rw [norm_div]
  have h : starRingEnd ℂ ((a : ℂ) + Complex.I) = (a : ℂ) - Complex.I := by simp [sub_eq_add_neg]
  rw [← h, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (denominators a).1)]
lemma norm_inv_factor (a : ℝ) : ‖ci a‖ = 1 := by
  rw [← conj_factor, Complex.norm_conj, norm_factor]
def U (g : ℕ → ℝ) (y : L2) : L2 :=
  ⟨fun k => c (g k) * y k, by
    refine y.2.of_norm_le fun k => ?_
    rw [norm_mul, norm_factor, one_mul]⟩
def V (g : ℕ → ℝ) (y : L2) : L2 :=
  ⟨fun k => ci (g k) * y k, by
    refine y.2.of_norm_le fun k => ?_
    rw [norm_mul, norm_inv_factor, one_mul]⟩
theorem inverse (g : ℕ → ℝ) (y : L2) : U g (V g y) = y ∧ V g (U g y) = y := by
  constructor
  · ext k
    change c (g k) * (ci (g k) * y k) = y k
    rw [← mul_assoc, inv_factor, one_mul]
  · ext k
    change ci (g k) * (c (g k) * y k) = y k
    rw [← mul_assoc, mul_comm (ci (g k)) (c (g k)), inv_factor, one_mul]
theorem preserves_inner (g : ℕ → ℝ) (u v : L2) : ⟪U g u, U g v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  change starRingEnd ℂ (c (g k) * u k) * (c (g k) * v k) = starRingEnd ℂ (u k) * v k
  rw [map_mul, conj_factor]
  calc
    _ = (c (g k) * ci (g k)) * (starRingEnd ℂ (u k) * v k) := by ring
    _ = _ := by rw [inv_factor, one_mul]
#print axioms inverse
#print axioms preserves_inner
end QCAL.Gradus079
