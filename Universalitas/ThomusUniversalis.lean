import Mathlib
noncomputable section
namespace QCAL.ThomusUniversalis
def radialSq (x y : ℝ) : ℝ := x^2+y^2
def gaussian (a x y : ℝ) : ℝ := (a/Real.pi)*Real.exp (-a*radialSq x y)
def exteriorMass (a R : ℝ) : ℝ := Real.exp (-a*R^2)
def interiorMass (a R : ℝ) : ℝ := 1-exteriorMass a R
theorem radialSq_nonneg (x y : ℝ) : 0≤radialSq x y := by
  unfold radialSq
  positivity
theorem gaussian_positive (a x y : ℝ) (ha : 0<a) : 0<gaussian a x y := by
  unfold gaussian
  exact mul_pos (div_pos ha Real.pi_pos) (Real.exp_pos _)
theorem gaussian_reflection (a x y : ℝ) :
    gaussian a (-x) (-y)=gaussian a x y := by
  unfold gaussian radialSq
  congr 2 <;> ring
theorem mass_restitution (a R : ℝ) : interiorMass a R+exteriorMass a R=1 := by
  unfold interiorMass
  ring
theorem exteriorMass_positive (a R : ℝ) : 0<exteriorMass a R := Real.exp_pos _
theorem exteriorMass_le_one (a R : ℝ) (ha : 0≤a) : exteriorMass a R≤1 := by
  unfold exteriorMass
  calc
    Real.exp (-a*R^2) ≤ Real.exp 0 := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha (sq_nonneg R)]
    _ = 1 := Real.exp_zero
theorem interiorMass_nonneg (a R : ℝ) (ha : 0≤a) : 0≤interiorMass a R := by
  unfold interiorMass
  linarith [exteriorMass_le_one a R ha]
theorem equivariant_cancellation (a xi x y : ℝ) :
    let E := Real.exp (-a*radialSq x y)
    (-(a*xi/Real.pi)*E*x+(a*xi/Real.pi)*E*x=0) ∧
    (-(a*xi/Real.pi)*E*y+(a*xi/Real.pi)*E*y=0) := by
  dsimp
  constructor <;> ring
theorem positive_transport (W r : ℝ) (bridge : W=r^2) : 0≤W := by
  rw [bridge]
  exact sq_nonneg r
#print axioms radialSq_nonneg
#print axioms gaussian_positive
#print axioms gaussian_reflection
#print axioms mass_restitution
#print axioms exteriorMass_positive
#print axioms exteriorMass_le_one
#print axioms interiorMass_nonneg
#print axioms equivariant_cancellation
#print axioms positive_transport
end QCAL.ThomusUniversalis
