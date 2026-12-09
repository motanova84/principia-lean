import Mathlib
noncomputable section
namespace QCAL.FibraEspectralUniversal
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def parametro (rho : ℂ) : ℂ := -Complex.I * (rho - 1/2)
theorem parametro_im (rho : ℂ) : (parametro rho).im = -(rho.re - 1/2) := by
  simp [parametro, Complex.mul_im]
theorem realidad_implica_plomada (rho : ℂ) (h : (parametro rho).im = 0) :
    rho.re = 1/2 := by
  have hh := parametro_im rho
  linarith
theorem fibra_simetrica (D : Submodule ℂ E) (H : D →ₗ[ℂ] E)
    (hs : ∀ u v : D, ⟪H u, (v : E)⟫_ℂ = ⟪(u : E), H v⟫_ℂ)
    (rho : ℂ) (u : D) (hne : (u : E) ≠ 0)
    (he : H u = parametro rho • (u : E)) : rho.re = 1/2 := by
  have h := hs u u
  rw [he, inner_smul_left, inner_smul_right] at h
  have hn : ⟪(u : E), (u : E)⟫_ℂ ≠ 0 := by
    simpa using hne
  have hc := mul_right_cancel₀ hn h
  apply realidad_implica_plomada rho
  have hi := congrArg Complex.im hc
  simp at hi
  linarith
#print axioms fibra_simetrica
end QCAL.FibraEspectralUniversal
