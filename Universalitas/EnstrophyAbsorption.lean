import Mathlib

namespace QCAL.EnstrophyAbsorption

/-! Algebraic core only. No PDE regularity or geometric Sobolev estimate
is asserted. Lean kernel verification pending. -/

theorem young_polynomial_identity (a b : ℝ) :
    a^4 + 3*b^4 - 4*a*b^3 =
      (a-b)^2 * ((a+b)^2 + 2*b^2) := by ring

theorem young_polynomial (a b : ℝ) :
    a*b^3 ≤ (a^4 + 3*b^4)/4 := by
  have h : 0 ≤ (a-b)^2 * ((a+b)^2 + 2*b^2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  rw [← young_polynomial_identity a b] at h
  linarith

noncomputable def Cnl (C nu : ℝ) : ℝ :=
  27*C^4/(32*nu^3)

-- X=b^4=(2nu/3)D, Y=a^4=(27 C^4/(8nu^3))E^3.
-- hS encodes the trilinear estimate after root rescaling.
theorem absorption_from_roots (C nu E D S a b : ℝ)
    (hb : b^4 = (2*nu/3)*D)
    (ha : a^4 = 4*Cnl C nu*E^3)
    (hS : S ≤ a*b^3) :
    S ≤ (nu/2)*D + Cnl C nu*E^3 := by
  have h := young_polynomial a b
  rw [ha,hb] at h
  linarith

-- K is the coefficient in the assumed half-enstrophy balance.
theorem conditional_enstrophy (nu K E D S dE A : ℝ)
    (hnu : 0 ≤ nu) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hbalance : dE/2 + nu*D + K*E ≤ S)
    (habs : S ≤ (nu/2)*D + A*E^3)
    (hdom : A*E^2 ≤ K) :
    dE ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_right hdom hE
  have h2 : A*E^3 ≤ K*E := by
    calc
      A*E^3 = (A*E^2)*E := by ring
      _ ≤ K*E := h1
  have h3 : 0 ≤ (nu/2)*D := mul_nonneg (by positivity) hD
  linarith

#print axioms young_polynomial_identity
#print axioms young_polynomial
#print axioms absorption_from_roots
#print axioms conditional_enstrophy
end QCAL.EnstrophyAbsorption
