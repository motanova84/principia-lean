import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial; no compilada. -/
noncomputable section
namespace QCAL.ReflectionArchive
theorem reflection_iff (s : ℂ) :
    (1 : ℂ) - starRingEnd ℂ s = s ↔ s.re = 1/2 := by
  constructor
  · intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  · intro h
    apply Complex.ext
    · simp
      linarith
    · simp
#print axioms reflection_iff
end QCAL.ReflectionArchive
