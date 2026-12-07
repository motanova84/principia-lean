import Mathlib
noncomputable section
namespace QCAL.LefschetzDynamica
theorem finite_cutoff_cancellation (D a b : ℝ) :
    (D+a)-(D+b)=a-b := by ring
theorem cutoff_independence (D₁ D₂ a b : ℝ) :
    (D₁+a)-(D₁+b)=(D₂+a)-(D₂+b) := by ring
def energyEven (a : ℝ) (n : ℕ) : ℝ := 2*a*(n : ℝ)
def energyOdd (a : ℝ) (n : ℕ) : ℝ := 2*a*((n : ℝ)+1)
theorem excited_pairing (a : ℝ) (n : ℕ) :
    energyEven a (n+1)=energyOdd a n := by simp [energyEven, energyOdd]
theorem even_ground_zero (a : ℝ) : energyEven a 0=0 := by simp [energyEven]
theorem odd_spectral_gap (a : ℝ) (ha : 0<a) (n : ℕ) :
    0<energyOdd a n := by unfold energyOdd; positivity
theorem torus_odd_obstruction : (2 : ℕ) ≠ 0 := by norm_num
theorem positive_reduction (even odd : ℝ) (he : 0≤even) (ho : odd=0) :
    0≤even-odd := by simpa [ho] using he
theorem weil_positive_of_norm_identity (W r : ℝ) (bridge : W=r^2) :
    0≤W := by rw [bridge]; exact sq_nonneg r
#print axioms finite_cutoff_cancellation
#print axioms cutoff_independence
#print axioms excited_pairing
#print axioms even_ground_zero
#print axioms odd_spectral_gap
#print axioms torus_odd_obstruction
#print axioms positive_reduction
#print axioms weil_positive_of_norm_identity
end QCAL.LefschetzDynamica
