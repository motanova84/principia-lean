import Mathlib
/- Autor: José Manuel Mota Burruezo. Fuente de conversación, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.CuantizacionGarganta
open Real
def EnEspectroGarganta (L c γ : ℝ) : Prop :=
  Real.cos (γ * L) = c
def autovalorGarganta (γ : ℝ) : ℝ := 1 / 4 + γ ^ 2
theorem simetria_altura_en_espectro_garganta (L c γ : ℝ)
    (hγ : EnEspectroGarganta L c γ) :
    EnEspectroGarganta L c (-γ) ∧
    autovalorGarganta (-γ) = autovalorGarganta γ ∧
    (1 / 4 : ℝ) ≤ autovalorGarganta γ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold EnEspectroGarganta at hγ ⊢
    have h_arg : (-γ) * L = -(γ * L) := by ring
    rw [h_arg, Real.cos_neg]
    exact hγ
  · unfold autovalorGarganta
    ring
  · unfold autovalorGarganta
    nlinarith [sq_nonneg γ]
theorem igualdad_cuadrados_desde_autovalor (γ₁ γ₂ : ℝ)
    (h_eig : autovalorGarganta γ₁ = autovalorGarganta γ₂) :
    γ₁ ^ 2 = γ₂ ^ 2 := by
  unfold autovalorGarganta at h_eig
  linarith
#print axioms simetria_altura_en_espectro_garganta
#print axioms igualdad_cuadrados_desde_autovalor
end QCAL.CuantizacionGarganta
