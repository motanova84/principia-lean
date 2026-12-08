import Mathlib
noncomputable section
open BigOperators
namespace QCAL.CoercivitasArithmetica
theorem correlation_identity (N C D : ℝ) (h : D=2*N-2*C) :
    -2*C=D-2*N := by linarith
def primeEnergy {m : ℕ} (a D : Fin m → ℝ) : ℝ := ∑ j, a j*D j
theorem prime_energy_nonnegative {m : ℕ} (a D : Fin m → ℝ)
    (ha : ∀ j, 0≤a j) (hD : ∀ j, 0≤D j) : 0≤primeEnergy a D := by
  unfold primeEnergy
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (hD j))
theorem disjoint_cancellation (a N D : ℝ) (hD : D=2*N) :
    a*D-2*a*N=0 := by rw [hD]; ring
theorem finite_regularization {m : ℕ} (a C D : Fin m → ℝ) (N : ℝ)
    (h : ∀ j, D j=2*N-2*C j) :
    (∑ j, a j*D j)-2*N*(∑ j, a j)= -(∑ j, 2*a j*C j) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j]
  ring
theorem localized_coercivity (W G P A C J B N : ℝ)
    (hWeil : W=G+P-A) (hArith : A=0)
    (hGamma : (C+J)*N≤G) (hPolar : -B*N≤P) :
    (C+J-B)*N≤W := by
  rw [hWeil,hArith]
  linarith
theorem strict_coercivity (W c N : ℝ) (hc : 0<c) (hN : 0<N)
    (h : c*N≤W) : 0<W := lt_of_lt_of_le (mul_pos hc hN) h
theorem combined_energy_bound (G A g a : ℝ) (hG : g≤G) (hA : a≤A) :
    g+a≤G+A := by linarith
#print axioms correlation_identity
#print axioms prime_energy_nonnegative
#print axioms disjoint_cancellation
#print axioms finite_regularization
#print axioms localized_coercivity
#print axioms strict_coercivity
#print axioms combined_energy_bound
end QCAL.CoercivitasArithmetica
