import Mathlib
/- Autor: José Manuel Mota Burruezo. Fuente de conversación, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.TransmissioYEspectroCritico
def autovalorAltura (γ : ℝ) : ℝ := 1 / 4 + γ ^ 2
def puntoCritico (γ : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
theorem identidad_critica_s_uno_menos_s (γ : ℝ) :
    puntoCritico γ * ((1 : ℂ) - puntoCritico γ) = ((autovalorAltura γ : ℝ) : ℂ) := by
  unfold puntoCritico autovalorAltura
  have h_alg :
      ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) *
        ((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))) =
      (((1 / 4 + γ ^ 2 : ℝ) : ℂ)) := by
    have h_i_sq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) *
          ((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)))
          = (1 / 4 : ℂ) - Complex.I * Complex.I * ((γ : ℂ) * (γ : ℂ)) := by ring
      _ = (1 / 4 : ℂ) - (-1) * ((γ : ℂ) * (γ : ℂ)) := by rw [h_i_sq]
      _ = (((1 / 4 + γ ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
  exact h_alg
theorem umbral_modo_nulo_y_paridad (γ : ℝ) :
    (1 / 4 : ℝ) ≤ autovalorAltura γ ∧
    (autovalorAltura γ = 1 / 4 ↔ γ = 0) ∧
    autovalorAltura (-γ) = autovalorAltura γ := by
  unfold autovalorAltura
  refine ⟨by nlinarith [sq_nonneg γ], ?_, by ring⟩
  constructor
  · intro h
    have hsq : γ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro hγ
    subst hγ
    ring
theorem balance_flujo_transmision (dn_plus dn_minus : ℂ)
    (h_flujo : dn_plus + dn_minus = 0) :
    dn_plus = -dn_minus ∧ ‖dn_plus‖ = ‖dn_minus‖ := by
  have h_eq : dn_plus = -dn_minus := eq_neg_of_add_eq_zero_left h_flujo
  refine ⟨h_eq, ?_⟩
  rw [h_eq, norm_neg]
#print axioms identidad_critica_s_uno_menos_s
#print axioms umbral_modo_nulo_y_paridad
#print axioms balance_flujo_transmision
end QCAL.TransmissioYEspectroCritico
