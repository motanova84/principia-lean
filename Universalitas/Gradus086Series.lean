import Mathlib
namespace QCAL.Gradus086
theorem series_bounds (w f : ℕ → ℝ) (hs : Summable w)
    (hb : ∀ k, |f k| ≤ w k) :
    Summable f ∧ -(∑' k, w k) ≤ ∑' k, f k ∧ (∑' k, f k) ≤ ∑' k, w k := by
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro k
    simpa [Real.norm_eq_abs] using hb k
  refine ⟨hf, ?_, ?_⟩
  · rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun k => (abs_le.mp (hb k)).1) hs.neg hf
  · exact Summable.tsum_le_tsum (fun k => (abs_le.mp (hb k)).2) hf hs
#print axioms series_bounds
end QCAL.Gradus086
