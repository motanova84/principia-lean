import Mathlib

/-! # Pons Coercivitatis — II.044
JMMB · QCAL · TUYOYOTU
Algebraic core only. No claim of RH or global NS regularity.
-/
noncomputable section
namespace QCAL.CoerciveDefectBridge

def arithmeticDefect (phi : ℝ) (rho : ℂ) : ℝ :=
  phi^2 * (rho.re - 1/2)^2

def hydrodynamicDefect (P c D : ℝ) : ℝ :=
  max 0 (P - c*D)

theorem arithmetic_defect_nonneg (phi : ℝ) (rho : ℂ) :
    0 ≤ arithmeticDefect phi rho := by
  unfold arithmeticDefect
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem arithmetic_defect_zero_iff (phi : ℝ) (rho : ℂ)
    (hp : phi ≠ 0) :
    arithmeticDefect phi rho = 0 ↔ rho.re = 1/2 := by
  unfold arithmeticDefect
  constructor
  · intro h
    have hs : (rho.re - 1/2)^2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hp)
    have hz : rho.re - 1/2 = 0 := by nlinarith
    linarith
  · intro h
    rw [h]
    ring

theorem hydrodynamic_defect_nonneg (P c D : ℝ) :
    0 ≤ hydrodynamicDefect P c D := by
  unfold hydrodynamicDefect
  exact le_max_left _ _

theorem hydrodynamic_defect_zero_iff (P c D : ℝ) :
    hydrodynamicDefect P c D = 0 ↔ P ≤ c*D := by
  unfold hydrodynamicDefect
  constructor
  · intro h
    have hh := le_max_right (0 : ℝ) (P-c*D)
    rw [h] at hh
    linarith
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

theorem cubic_scaling_obstruction (P c D a : ℝ)
    (hP : 0 < P) (ha : 0 < a) (hlarge : c*D/P < a) :
    c*a^2*D < a^3*P := by
  have h : c*D < a*P := (div_lt_iff₀ hP).mp hlarge
  have hm := mul_lt_mul_of_pos_right h (pow_pos ha 2)
  calc
    c*a^2*D = (c*D)*a^2 := by ring
    _ < (a*P)*a^2 := hm
    _ = a^3*P := by ring

theorem no_uniform_cubic_absorption (P c D : ℝ) (hP : 0 < P) :
    ¬ (∀ a : ℝ, 0 < a → a^3*P ≤ c*a^2*D) := by
  intro h
  let a := max 1 (c*D/P + 1)
  have ha : 0 < a := by
    have h1 : (1 : ℝ) ≤ a := le_max_left _ _
    linarith
  have hlarge : c*D/P < a := by
    have h1 : c*D/P + 1 ≤ a := le_max_right _ _
    linarith
  exact (not_lt_of_ge (h a ha))
    (cubic_scaling_obstruction P c D a hP ha hlarge)

theorem comparable_defects_zero_iff (R N c1 c2 : ℝ)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hc1 : 0 < c1)
    (hlower : c1*R ≤ N) (hupper : N ≤ c2*R) :
    R = 0 ↔ N = 0 := by
  constructor
  · intro h
    rw [h, mul_zero] at hupper
    exact le_antisymm hupper hN
  · intro h
    rw [h] at hlower
    have hr : R ≤ 0 := nonpos_of_mul_nonpos_right hlower hc1
    exact le_antisymm hr hR

theorem enstrophy_balance_nonpositive (dE P c D : ℝ)
    (hbalance : dE + c*D ≤ P) (habsorb : P ≤ c*D) :
    dE ≤ 0 := by
  linarith

#print axioms arithmetic_defect_zero_iff
#print axioms hydrodynamic_defect_zero_iff
#print axioms cubic_scaling_obstruction
#print axioms no_uniform_cubic_absorption
#print axioms comparable_defects_zero_iff
#print axioms enstrophy_balance_nonpositive
end QCAL.CoerciveDefectBridge
