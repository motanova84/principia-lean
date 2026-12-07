import Mathlib
noncomputable section
namespace QCAL.LocalisatioCohomologica
structure Point where
  u : ℝ
  v : ℝ
  z : ℝ
def J (p : Point) : Point := ⟨-p.u,-p.v,-p.z⟩
def R (p : Point) : Point := ⟨p.u,p.v,-p.z⟩
theorem J_involution (p : Point) : J (J p)=p := by
  cases p
  simp [J]
theorem R_involution (p : Point) : R (R p)=p := by
  cases p
  simp [R]
theorem involutions_commute (p : Point) : J (R p)=R (J p) := by rfl
theorem axial_fixed_iff (p : Point) : R p=p ↔ p.z=0 := by
  constructor
  · intro h
    have hz := congrArg Point.z h
    change -p.z=p.z at hz
    linarith
  · intro hz
    cases p with
    | mk u v z =>
      change z=0 at hz
      subst z
      simp [R]
def normalPotential (a x y : ℝ) : ℝ := a*(x^2+y^2)
theorem normal_potential_nonneg (a x y : ℝ) (ha : 0≤a) :
    0≤normalPotential a x y := by
  unfold normalPotential
  positivity
theorem normal_potential_zero_iff (a x y : ℝ) (ha : 0<a) :
    normalPotential a x y=0 ↔ x=0 ∧ y=0 := by
  unfold normalPotential
  constructor
  · intro h
    have hs : x^2+y^2=0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt ha)
    constructor <;> nlinarith
  · rintro ⟨rfl,rfl⟩
    ring
theorem relative_cancellation (tail even odd : ℝ) :
    (tail+even)-(tail+odd)=even-odd := by ring
theorem positive_realization (W r : ℝ) (bridge : W=r^2) :
    0≤W := by rw [bridge]; exact sq_nonneg r
#print axioms J_involution
#print axioms R_involution
#print axioms involutions_commute
#print axioms axial_fixed_iff
#print axioms normal_potential_nonneg
#print axioms normal_potential_zero_iff
#print axioms relative_cancellation
#print axioms positive_realization
end QCAL.LocalisatioCohomologica
