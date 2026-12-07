import Mathlib
namespace QCAL.GlobalSpectralDensityPositivity

def comb (w x : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, w n * Real.cos (t * x n)

def mass (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, w n

theorem comb_upper (w x : ℕ → ℝ) (N : ℕ) (t : ℝ)
    (hw : ∀ n, 0 ≤ w n) : comb w x N t ≤ mass w N := by
  unfold comb mass
  apply Finset.sum_le_sum
  intro n hn
  calc
    w n * Real.cos (t * x n) ≤ w n * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hw n)
    _ = w n := mul_one _

theorem conditional_positivity (w x : ℕ → ℝ) (N : ℕ) (t b : ℝ)
    (hw : ∀ n, 0 ≤ w n) (hb : mass w N ≤ b) :
    0 ≤ b - comb w x N t := by
  exact sub_nonneg.mpr (le_trans (comb_upper w x N t hw) hb)

theorem origin_obstruction (w x : ℕ → ℝ) (N : ℕ) (b : ℝ)
    (hw : ∀ n, 0 ≤ w n) (hb : b < 0) :
    b - comb w x N 0 < 0 := by
  have hm : 0 ≤ mass w N := Finset.sum_nonneg fun n _ => hw n
  have he : comb w x N 0 = mass w N := by
    simp [comb, mass]
  rw [he]
  linarith

theorem quadratic_samples_nonneg (r : ℕ → ℝ) (f : ℕ → ℂ) (M : ℕ)
    (hr : ∀ n, 0 ≤ r n) :
    0 ≤ ∑ n ∈ Finset.range M, r n * ‖f n‖^2 := by
  exact Finset.sum_nonneg fun n _ => mul_nonneg (hr n) (sq_nonneg _)

#print axioms comb_upper
#print axioms conditional_positivity
#print axioms origin_obstruction
#print axioms quadratic_samples_nonneg
end QCAL.GlobalSpectralDensityPositivity
