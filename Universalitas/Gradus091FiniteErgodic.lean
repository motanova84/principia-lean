import Mathlib
/-! JMMB — II.091. Reconstructed candidate, not compiled.
The scalar modal limit is stated explicitly as a premise for this generic lifting lemma.
-/
noncomputable section
namespace QCAL.Gradus091
open Filter Topology BigOperators
def projection (g w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, if g k = 0 then w k else 0
theorem finite_projection (m : ℝ → ℝ → ℝ) (g w : ℕ → ℝ) (N : ℕ)
    (hm : ∀ a : ℝ, Tendsto (m a) atTop (𝓝 (if a = 0 then 1 else 0))) :
    Tendsto (fun T : ℝ => ∑ k ∈ Finset.range N, m (g k) T * w k)
      atTop (𝓝 (projection g w N)) := by
  unfold projection
  refine tendsto_finset_sum (Finset.range N) fun k _ => ?_
  have h := (hm (g k)).mul_const (w k)
  by_cases hk : g k = 0 <;> simpa [hk] using h
theorem projection_zero (g w : ℕ → ℝ) (N : ℕ)
    (hg : ∀ k ∈ Finset.range N, g k ≠ 0) : projection g w N = 0 := by
  unfold projection
  exact Finset.sum_eq_zero fun k hk => if_neg (hg k hk)
theorem finite_decay (m : ℝ → ℝ → ℝ) (g w : ℕ → ℝ) (N : ℕ)
    (hm : ∀ a : ℝ, Tendsto (m a) atTop (𝓝 (if a = 0 then 1 else 0)))
    (hg : ∀ k ∈ Finset.range N, g k ≠ 0) :
    Tendsto (fun T : ℝ => ∑ k ∈ Finset.range N, m (g k) T * w k) atTop (𝓝 0) := by
  simpa [projection_zero g w N hg] using finite_projection m g w N hm
#print axioms finite_projection
#print axioms finite_decay
end QCAL.Gradus091
