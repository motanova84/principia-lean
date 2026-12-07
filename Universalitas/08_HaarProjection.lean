import Mathlib

namespace QCAL.HaarProjection

/-! Algebraic consequences of Haar invariance.
The integral construction and its invariance are separate analytic obligations.
No claim of prime selection or kernel audit is made here. -/

theorem invariant_average_zero (a c : ℂ)
    (h : c * a = a) (hc : c ≠ 1) : a = 0 := by
  have he : (c - 1) * a = 0 := by
    calc
      (c - 1) * a = c * a - a := by ring
      _ = 0 := by rw [h, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hc)

section Projection
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem average_idempotent (P : V →ₗ[ℂ] V)
    (Invariant : V → Prop)
    (himage : ∀ v, Invariant (P v))
    (hfix : ∀ v, Invariant v → P v = v) :
    ∀ v, P (P v) = P v := by
  intro v
  exact hfix (P v) (himage v)

theorem invariant_iff_fixed (P : V →ₗ[ℂ] V)
    (Invariant : V → Prop)
    (himage : ∀ v, Invariant (P v))
    (hfix : ∀ v, Invariant v → P v = v)
    (v : V) : Invariant v ↔ P v = v := by
  constructor
  · exact hfix v
  · intro h
    simpa only [h] using himage v

end Projection

#print axioms invariant_average_zero
#print axioms average_idempotent
#print axioms invariant_iff_fixed
end QCAL.HaarProjection
