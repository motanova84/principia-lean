import Mathlib
/-! II.041 — Algebraic core, not a proof of global Navier–Stokes regularity. -/
noncomputable section
namespace QCAL.CoercivitasUniversalis
theorem young_identity (a b : ℝ) :
    a^4 + 3*b^4 - 4*a*b^3 = (a-b)^2*((a+b)^2+2*b^2) := by ring
theorem young_polynomial (a b : ℝ) :
    4*a*b^3 ≤ a^4+3*b^4 := by
  have h : 0 ≤ (a-b)^2*((a+b)^2+2*b^2) := by positivity
  rw [← young_identity] at h
  linarith
def nonlinearCoefficient (nu CS : ℝ) : ℝ := 27*CS^4/(32*nu^3)
theorem coefficient_positive (nu CS : ℝ) (hnu : 0<nu) (hCS : 0<CS) :
    0<nonlinearCoefficient nu CS := by
  unfold nonlinearCoefficient
  positivity
theorem reduced_enstrophy_balance (E D dE P nu K A : ℝ)
    (balance : dE/2+nu*D+K*E≤P)
    (absorption : P≤nu/2*D+A*E^3) :
    dE/2+nu/2*D≤A*E^3-K*E := by linarith
theorem subcritical_stability (E D dE nu K A : ℝ)
    (hE : 0≤E) (hD : 0≤D) (hnu : 0≤nu)
    (hthreshold : A*E^2≤K)
    (balance : dE/2+nu/2*D≤A*E^3-K*E) : dE≤0 := by
  have hc := mul_le_mul_of_nonneg_right hthreshold hE
  have hd : 0≤nu/2*D := by positivity
  nlinarith
theorem transverse_zero_iff (z a : ℝ) (ha : 0<a) :
    a*z^2=0 ↔ z=0 := by
  constructor
  · intro h
    have hz : z^2=0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt ha)
    nlinarith
  · intro hz
    simp [hz]
theorem scaling_obstruction (K A : ℝ) (hK : 0≤K) (hA : 0<A) :
    ∃ l : ℝ, 0<l ∧ K*l<A*l^3 := by
  let l := K/A+1
  have hdiv : 0≤K/A := div_nonneg hK (le_of_lt hA)
  have hl : 0<l := by dsimp [l]; linarith
  have hge : 1≤l := by dsimp [l]; linarith
  have hmul : A*(K/A)=K := by field_simp [ne_of_gt hA]
  have hAl : A*l=K+A := by dsimp [l]; linarith [hmul]
  have hstep : A*l≤A*l^2 := by
    have h := mul_nonneg (le_of_lt hA) (mul_nonneg (le_of_lt hl) (sub_nonneg.mpr hge))
    nlinarith
  have hlt : K<A*l^2 := by linarith
  refine ⟨l,hl,?_⟩
  have h := mul_lt_mul_of_pos_right hlt hl
  nlinarith
theorem positive_arithmetic_transport (W r : ℝ) (bridge : W=r^2) :
    0≤W := by rw [bridge]; exact sq_nonneg r
#print axioms young_identity
#print axioms young_polynomial
#print axioms coefficient_positive
#print axioms reduced_enstrophy_balance
#print axioms subcritical_stability
#print axioms transverse_zero_iff
#print axioms scaling_obstruction
#print axioms positive_arithmetic_transport
end QCAL.CoercivitasUniversalis
