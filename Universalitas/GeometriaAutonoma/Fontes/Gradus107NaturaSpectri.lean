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
  rw [← Real.exp_le_exp, Real.exp_log hp]
  constructor
  · intro h
    apply (le_div_iff₀ hA).mpr
    linarith [show A * Real.exp v = Real.exp v * A by ring]
  · intro h
    have hh := (le_div_iff₀ hA).mp h
    linarith [show A * Real.exp v = Real.exp v * A by ring]
#print axioms turning_point
#print axioms allowed_region
end QCAL.NaturaSpectriArchive
