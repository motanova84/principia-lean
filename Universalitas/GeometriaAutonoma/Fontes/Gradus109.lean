import Mathlib
/- Autor: José Manuel Mota Burruezo. Fuente de conversación, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.ClausuraGargantaYSimetriaXi
theorem simetria_xi_linea_critica (ξ : ℂ → ℂ)
    (h_func : ∀ s : ℂ, ξ (1 - s) = ξ s) (γ : ℝ) :
    ξ ((1 / 2 : ℂ) + Complex.I * ((-γ : ℝ) : ℂ)) =
      ξ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) := by
  have h_s : (1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) =
      (1 / 2 : ℂ) + Complex.I * ((-γ : ℝ) : ℂ) := by
    push_cast
    ring
  have h_xi := h_func ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))
  rw [h_s] at h_xi
  exact h_xi
theorem ruptura_espectral_umbral (γ : ℝ) :
    ((1 / 4 : ℝ) + γ ^ 2) - (1 / 4 : ℝ) = γ ^ 2 ∧
    (γ ≠ 0 → 0 < ((1 / 4 : ℝ) + γ ^ 2) - (1 / 4 : ℝ)) := by
  refine ⟨by ring, fun hγ => ?_⟩
  have h_sub : ((1 / 4 : ℝ) + γ ^ 2) - (1 / 4 : ℝ) = γ ^ 2 := by ring
  rw [h_sub]
  exact sq_pos_of_ne_zero hγ
#print axioms simetria_xi_linea_critica
#print axioms ruptura_espectral_umbral
end QCAL.ClausuraGargantaYSimetriaXi
