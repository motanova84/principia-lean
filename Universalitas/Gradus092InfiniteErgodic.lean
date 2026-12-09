import Mathlib
/-! JMMB — II.092. Reconstructed uncompiled candidate.
Generic lifting from modal convergence and summable nonnegative weights.
-/
noncomputable section
namespace QCAL.Gradus092
open Filter Topology BigOperators

theorem infinite_projection (m : ℝ → ℝ → ℝ) (g w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable w)
    (hb : ∀ a T : ℝ, 0 < T → |m a T| ≤ 1)
    (hm : ∀ a : ℝ, Tendsto (m a) atTop (𝓝 (if a = 0 then 1 else 0))) :
    Tendsto (fun T : ℝ => ∑' k, m (g k) T * w k)
      atTop (𝓝 (∑' k, if g k = 0 then w k else 0)) := by
  let p : ℕ → ℝ := fun k => if g k = 0 then w k else 0
  have hp : Summable p := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
    · by_cases hk : g k = 0 <;> simp [p, hk, hw]
    · by_cases hk : g k = 0 <;> simp [p, hk, hw]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := hs.tendsto_sum_tsum_nat
  rw [Metric.tendsto_nhds] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht (ε/4) (by linarith))
  have htail : (∑' k, w (k+N)) < ε/4 := by
    have hh := hN N le_rfl
    rw [Real.dist_eq, ← hs.sum_add_tsum_nat_add N] at hh
    have hn : 0 ≤ ∑' k, w (k+N) := tsum_nonneg fun k => hw _
    rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hn] at hh
    exact hh
  have hfin : Tendsto (fun T : ℝ => ∑ k ∈ Finset.range N, m (g k) T * w k)
      atTop (𝓝 (∑ k ∈ Finset.range N, p k)) := by
    refine tendsto_finset_sum (Finset.range N) fun k _ => ?_
    have h := (hm (g k)).mul_const (w k)
    by_cases hk : g k = 0 <;> simpa [p, hk] using h
  rw [Metric.tendsto_nhds] at hfin
  filter_upwards [eventually_gt_atTop (0 : ℝ), hfin (ε/2) (by linarith)] with T hT hf
  let f : ℕ → ℝ := fun k => m (g k) T * w k
  have hfb : ∀ k, |f k| ≤ w k := by
    intro k
    rw [show f k = m (g k) T * w k by rfl, abs_mul, abs_of_nonneg (hw k)]
    simpa using mul_le_mul_of_nonneg_right (hb (g k) T hT) (hw k)
  have hpb : ∀ k, |p k| ≤ w k := by
    intro k
    by_cases hk : g k = 0 <;> simp [p, hk, abs_of_nonneg (hw k), hw k]
  have hfs : Summable f := Summable.of_norm_bounded hs (fun k => by simpa [Real.norm_eq_abs] using hfb k)
  have tail_bound (v : ℕ → ℝ) (hv : Summable v) (hvle : ∀ k, |v k| ≤ w k) :
      |∑' k, v (k+N)| ≤ ∑' k, w (k+N) := by
    have hvs : Summable (fun k => v (k+N)) := (summable_nat_add_iff N).mpr hv
    have hws : Summable (fun k => w (k+N)) := (summable_nat_add_iff N).mpr hs
    calc
      _ ≤ ∑' k, |v (k+N)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hvs.norm
      _ ≤ _ := Summable.tsum_le_tsum (fun k => hvle _) hvs.abs hws
  have hft := tail_bound f hfs hfb
  have hpt := tail_bound p hp hpb
  change dist (∑' k, f k) (∑' k, p k) < ε
  rw [Real.dist_eq, ← hfs.sum_add_tsum_nat_add N, ← hp.sum_add_tsum_nat_add N]
  change dist (∑ k ∈ Finset.range N, f k) (∑ k ∈ Finset.range N, p k) < ε/2 at hf
  rw [Real.dist_eq] at hf
  calc
    _ = |((∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, p k) +
        ((∑' k, f (k+N)) - ∑' k, p (k+N))| := by ring_nf
    _ ≤ |(∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, p k| +
        |(∑' k, f (k+N)) - ∑' k, p (k+N)| := abs_add_le _ _
    _ ≤ |(∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, p k| +
        (|∑' k, f (k+N)| + |∑' k, p (k+N)|) := by
          gcongr
          exact abs_sub_le _ _
    _ < ε := by linarith
#print axioms infinite_projection
end QCAL.Gradus092
