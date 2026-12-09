import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.SpectrumUnitatisWeil
/-- Generic sum; primo is a SIGNED contribution, not the unsigned prime measure. -/
def funcionalWeil (polar arq primo : ℝ) : ℝ := polar + arq + primo
theorem positividad_funcionalWeil_desde_componentes
    (polar arq primo : ℝ)
    (h_polar : 0 ≤ polar) (h_arq : 0 ≤ arq) (h_primo : 0 ≤ primo) :
    0 ≤ funcionalWeil polar arq primo := by
  unfold funcionalWeil
  linarith
theorem simetria_y_energia_critica (γ : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
    (1 : ℂ) - starRingEnd ℂ s = s ∧
    s * ((1 : ℂ) - s) = (((1 / 4 + γ ^ 2 : ℝ) : ℂ)) := by
  intro s
  have h_refl : (1 : ℂ) - starRingEnd ℂ s = s := by
    dsimp [s]
    have h_conj :
        starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) =
          (1 / 2 : ℂ) - Complex.I * (γ : ℂ) := by
      simp [map_add, map_mul, Complex.conj_I, conj_ofReal, sub_eq_add_neg]
    rw [h_conj]
    ring
  have h_prod : s * ((1 : ℂ) - s) = (((1 / 4 + γ ^ 2 : ℝ) : ℂ)) := by
    dsimp [s]
    have h_i_sq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) *
          ((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)))
          = (1 / 4 : ℂ) - Complex.I * Complex.I * ((γ : ℂ) * (γ : ℂ)) := by ring
      _ = (1 / 4 : ℂ) - (-1) * ((γ : ℂ) * (γ : ℂ)) := by rw [h_i_sq]
      _ = (((1 / 4 + γ ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
  exact ⟨h_refl, h_prod⟩
#print axioms positividad_funcionalWeil_desde_componentes
#print axioms simetria_y_energia_critica
end QCAL.SpectrumUnitatisWeil
