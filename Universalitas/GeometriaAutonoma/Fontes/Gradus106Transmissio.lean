import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial algebraica; no compilada. No constituye formalización de clausurabilidad ni del espectro esencial. -/
noncomputable section
namespace QCAL.TransmissioArchive
theorem transformed_flux (w₁ w₂ d₁ d₂ : ℂ) (hc : w₁ = w₂)
    (hf : d₁ + d₂ + (w₁ + w₂)/2 = 0) :
    d₁ + d₂ = -w₁ := by
  rw [← hc] at hf
  linear_combination hf
theorem odd_trace_zero (w₁ w₂ : ℂ) (hc : w₁ = w₂) (ho : w₂ = -w₁) :
    w₁ = 0 := by
  rw [ho] at hc
  linear_combination hc / 2
theorem even_robin (w d : ℂ) (hf : d + d + (w+w)/2 = 0) :
    d + w/2 = 0 := by linear_combination hf / 2
#print axioms transformed_flux
#print axioms odd_trace_zero
#print axioms even_robin
end QCAL.TransmissioArchive
