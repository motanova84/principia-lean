import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial algebraica; no compilada. No constituye formalización de clausurabilidad ni del espectro esencial. -/
noncomputable section
namespace QCAL.NaturaSpectriArchive
def potential (A v : ℝ) : ℝ := 1/4 + A * Real.exp v
theorem turning_point (A T : ℝ) (hA : 0 < A) (hT : 0 < T) :
    potential A (Real.log (T^2/A)) = 1/4 + T^2 := by
  unfold potential
  rw [Real.exp_log (by positivity)]
  field_simp [ne_of_gt hA] <;> ring
theorem allowed_region (A T v : ℝ) (hA : 0 < A) (hT : 0 < T) :
    potential A v ≤ 1/4 + T^2 ↔ v ≤ Real.log (T^2/A) := by
  unfold potential
  have hp : 0 < T^2/A := by positivity
  calc
    1 / 4 + A * Real.exp v ≤ 1 / 4 + T ^ 2 ↔ A * Real.exp v ≤ T ^ 2 := by
      constructor <;> intro h <;> linarith
    _ ↔ Real.exp v ≤ T ^ 2 / A := by
      rw [le_div_iff₀ hA, mul_comm (Real.exp v) A]
    _ ↔ Real.exp v ≤ Real.exp (Real.log (T ^ 2 / A)) := by rw [Real.exp_log hp]
    _ ↔ v ≤ Real.log (T ^ 2 / A) := Real.exp_le_exp
#print axioms turning_point
#print axioms allowed_region
end QCAL.NaturaSpectriArchive
