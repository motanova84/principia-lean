import Mathlib
/-! II.047 — Origo Constantis. JMMB · QCAL ∞³.
Conditional geometric frequency selection, not an independent derivation of 141.7001 Hz. -/
noncomputable section
namespace QCAL.PureGeometricFrequencyPrediction
structure Geometry where
  planckLength : ℝ
  causalSpeed : ℝ
  hierarchy : ℝ
  length_pos : 0 < planckLength
  speed_pos : 0 < causalSpeed
  hierarchy_pos : 0 < hierarchy
def radius (G : Geometry) : ℝ := G.hierarchy * G.planckLength
def circumference (G : Geometry) : ℝ := 2 * Real.pi * radius G
def predictedFrequency (G : Geometry) : ℝ := G.causalSpeed / circumference G
def wavelengthHierarchy (G : Geometry) : ℝ := 2 * Real.pi * G.hierarchy
theorem radius_positive (G : Geometry) : 0 < radius G :=
  mul_pos G.hierarchy_pos G.length_pos
theorem circumference_positive (G : Geometry) : 0 < circumference G := by
  unfold circumference
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (radius_positive G)
theorem frequency_positive (G : Geometry) : 0 < predictedFrequency G :=
  div_pos G.speed_pos (circumference_positive G)
theorem hierarchy_conversion (G : Geometry) :
    circumference G = wavelengthHierarchy G * G.planckLength := by
  unfold circumference radius wavelengthHierarchy
  ring
def phaseResidual (G : Geometry) (f : ℝ) : ℝ := circumference G * f - G.causalSpeed
theorem unique_phase_root (G : Geometry) (f : ℝ) :
    phaseResidual G f = 0 ↔ f = predictedFrequency G := by
  have hn := ne_of_gt (circumference_positive G)
  unfold phaseResidual predictedFrequency
  constructor
  · intro h
    apply (eq_div_iff hn).mpr
    linarith
  · intro h
    have hm := (eq_div_iff hn).mp h
    linarith
theorem arbitrary_frequency_calibration (lp c f : ℝ)
    (hlp : 0 < lp) (hc : 0 < c) (hf : 0 < f) :
    ∃ G : Geometry, G.planckLength = lp ∧ G.causalSpeed = c ∧ predictedFrequency G = f := by
  have hp := Real.pi_pos
  let J := c / (2 * Real.pi * lp * f)
  have hJ : 0 < J := by dsimp [J]; positivity
  let G : Geometry := ⟨lp, c, J, hlp, hc, hJ⟩
  refine ⟨G, rfl, rfl, ?_⟩
  unfold predictedFrequency circumference radius
  dsimp [G, J]
  field_simp [ne_of_gt hlp, ne_of_gt hc, ne_of_gt hf, Real.pi_ne_zero] <;> ring
#print axioms radius_positive
#print axioms circumference_positive
#print axioms frequency_positive
#print axioms hierarchy_conversion
#print axioms unique_phase_root
#print axioms arbitrary_frequency_calibration
end QCAL.PureGeometricFrequencyPrediction
