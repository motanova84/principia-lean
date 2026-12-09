import Mathlib
/-! Autor: José Manuel Mota Burruezo. Variante propuesta en conversación, comentarios abreviados. No compilada. -/
noncomputable section
namespace QCAL.PrincipiumNonCircularitatis
def coeficienteWeyl (b : ℝ) : ℝ := 2 / (b * Real.pi)
def coeficienteRiemann : ℝ := 1 / (2 * Real.pi)
theorem exponente_necesario (b : ℝ) (hb : 0 < b) :
    coeficienteWeyl b = coeficienteRiemann ↔ b = 4 := by
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hb₀ : b ≠ 0 := ne_of_gt hb
  unfold coeficienteWeyl coeficienteRiemann
  constructor
  · intro h
    have h₁ : (2 : ℝ) * (2 * Real.pi) = 1 * (b * Real.pi) :=
      (div_eq_div_iff (mul_ne_zero hb₀ hp) (mul_ne_zero (by norm_num) hp)).mp h
    have h₂ : (b - 4) * Real.pi = 0 := by linarith
    have h₃ : b - 4 = 0 := (mul_eq_zero.mp h₂).resolve_right hp
    linarith
  · intro h
    subst b
    field_simp [hp] <;> ring
theorem discrepancia_geometria_original : coeficienteWeyl 1 = 4 * coeficienteRiemann := by
  unfold coeficienteWeyl coeficienteRiemann
  field_simp [ne_of_gt Real.pi_pos] <;> ring
theorem longitud_constante_insuficiente (L : ℝ) (ell : ℝ → ℝ)
    (h_unbounded : ∀ M : ℝ, ∃ T : ℝ, 0 < T ∧ M < ell T) :
    ¬ (∀ T : ℝ, 0 < T → ell T = L) := by
  intro h
  obtain ⟨T, hT, hlt⟩ := h_unbounded L
  rw [h T hT] at hlt
  exact (lt_irrefl L) hlt
#print axioms exponente_necesario
#print axioms discrepancia_geometria_original
#print axioms longitud_constante_insuficiente
end QCAL.PrincipiumNonCircularitatis
