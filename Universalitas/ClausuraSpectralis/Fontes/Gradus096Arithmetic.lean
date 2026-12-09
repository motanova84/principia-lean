import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial; no compilada. -/
noncomputable section
namespace QCAL.ArithmeticArchive
def spectral (s : ℂ) := -Complex.I * (s - 1/2)
theorem spectral_im (s : ℂ) : (spectral s).im = 1/2 - s.re := by
  simp [spectral, Complex.mul_im]
theorem critical_of_real (s : ℂ) (h : (spectral s).im = 0) : s.re = 1/2 := by
  rw [spectral_im] at h
  linarith
theorem energy_balance (P D nu dE : ℝ) (h : max 0 (P-nu*D)=0)
    (hb : dE=P-nu*D) : dE ≤ 0 := by
  have hh := le_max_right 0 (P-nu*D)
  rw [h] at hh
  linarith
#print axioms spectral_im
#print axioms critical_of_real
#print axioms energy_balance
end QCAL.ArithmeticArchive
