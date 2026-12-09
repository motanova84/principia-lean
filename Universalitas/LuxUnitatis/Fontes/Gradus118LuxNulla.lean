import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.LuzLogaritmicaNodosPrimos
def vNodoPrimo (p : ℕ) : ℝ := Real.log (p : ℝ)
theorem distancia_luminica_nodos_primos (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    vNodoPrimo q - vNodoPrimo p = Real.log ((q : ℝ) / (p : ℝ)) := by
  unfold vNodoPrimo
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos)]
theorem onda_luminica_critica_nodo_primo (p : ℕ) (γ : ℝ) :
    Real.exp (-(vNodoPrimo p) / 2) * Real.exp ((vNodoPrimo p) / 2) = 1 ∧
    Complex.exp (-(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (vNodoPrimo p : ℂ))) =
      ((Real.exp (-(vNodoPrimo p) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (γ : ℂ) * (vNodoPrimo p : ℂ)) ∧
    ‖Complex.exp (-Complex.I * (γ : ℂ) * (vNodoPrimo p : ℂ))‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.exp_add]
    have h0 : -(vNodoPrimo p) / 2 + (vNodoPrimo p) / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  · rw [← Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h_arg :
        -Complex.I * (γ : ℂ) * (vNodoPrimo p : ℂ) =
          (((-(γ * vNodoPrimo p)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h_arg, Complex.norm_exp_ofReal_mul_I]
#print axioms distancia_luminica_nodos_primos
#print axioms onda_luminica_critica_nodo_primo
end QCAL.LuzLogaritmicaNodosPrimos
