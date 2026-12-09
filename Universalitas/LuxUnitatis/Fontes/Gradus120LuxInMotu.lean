import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.LuxLogarithmica
def f₀ : ℝ := 141.7001
def Psi : ℝ := 0.999999
def faseLuz (γ v : ℝ) : ℂ :=
  Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))
def amplitudLuz (γ v : ℝ) : ℂ :=
  Complex.exp ((-(1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (v : ℂ))
def longitudPrima (p : ℕ) : ℝ := Real.log (p : ℝ)
def nodoPrimo (γ : ℝ) (p : ℕ) : ℂ := faseLuz γ (longitudPrima p)
theorem composicion_fase (γ v w : ℝ) :
    faseLuz γ (v + w) = faseLuz γ v * faseLuz γ w := by
  unfold faseLuz
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
theorem origen_fase (γ : ℝ) : faseLuz γ 0 = 1 := by simp [faseLuz]
theorem composicion_multiplicativa (γ x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    faseLuz γ (Real.log (x * y)) =
      faseLuz γ (Real.log x) * faseLuz γ (Real.log y) := by
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy)]
  exact composicion_fase γ _ _
theorem reciprocidad_amplitud (γ v : ℝ) :
    amplitudLuz γ v * amplitudLuz γ (-v) = 1 := by
  unfold amplitudLuz
  rw [← Complex.exp_add]
  have h :
      (-(1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (v : ℂ) +
      (-(1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * ((-v : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero]
theorem repeticion_fase (γ v : ℝ) (r : ℕ) :
    faseLuz γ ((r : ℝ) * v) = faseLuz γ v ^ r := by
  induction r with
  | zero => simp [faseLuz]
  | succ r ih =>
      have h : ((r + 1 : ℕ) : ℝ) * v = (r : ℝ) * v + v := by
        push_cast
        ring
      rw [h, composicion_fase, ih, pow_succ]
theorem recorrido_nodo_primo (γ : ℝ) (p r : ℕ) :
    faseLuz γ ((r : ℝ) * longitudPrima p) = nodoPrimo γ p ^ r := by
  exact repeticion_fase γ (longitudPrima p) r
#print axioms composicion_fase
#print axioms composicion_multiplicativa
#print axioms reciprocidad_amplitud
#print axioms repeticion_fase
#print axioms recorrido_nodo_primo
end QCAL.LuxLogarithmica
