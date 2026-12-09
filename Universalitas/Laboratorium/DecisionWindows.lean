import Mathlib
/-! Laboratorium QCAL — deterministic decision lemmas.
Statistical coverage is a separate hypothesis; compilation pending. -/
namespace QCAL.Laboratorium

theorem disjoint_of_excess (m p u t : ℝ)
    (h : t + u < |m - p|) :
    m + u < p - t ∨ p + t < m - u := by
  rcases abs_cases (m - p) with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at h
    right
    linarith
  · rw [he] at h
    left
    linarith

theorem contained_of_margin (m p u t : ℝ)
    (h : |m - p| + u ≤ t) :
    p - t ≤ m - u ∧ m + u ≤ p + t := by
  have hp := le_abs_self (m - p)
  have hn := neg_le_abs (m - p)
  constructor <;> linarith

theorem common_variance_floor (v c : ℝ) (hv : 0 ≤ v) :
    c^2 ≤ v + c^2 := by linarith

#print axioms disjoint_of_excess
#print axioms contained_of_margin
#print axioms common_variance_floor
end QCAL.Laboratorium
