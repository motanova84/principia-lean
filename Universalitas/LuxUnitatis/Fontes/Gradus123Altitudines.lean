import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.AlturasDesdeNodosPrimos
open Real
def fasePrimo (γ : ℝ) (p r : ℕ) : ℂ :=
  Complex.exp (Complex.I * (γ : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))
def amplitudCriticaPrimo (γ : ℝ) (p r : ℕ) : ℂ :=
  ((Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) : ℝ) : ℂ) * fasePrimo γ p r
theorem fasePrimo_unitaria_y_conjugada (γ : ℝ) (p r : ℕ) :
    ‖fasePrimo γ p r‖ = 1 ∧
    fasePrimo (-γ) p r = starRingEnd ℂ (fasePrimo γ p r) := by
  have h_re_arg :
      Complex.I * (γ : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
        (((γ * ((r : ℝ) * Real.log (p : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h_neg_arg :
      Complex.I * ((-γ : ℝ) : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
        (((-(γ * ((r : ℝ) * Real.log (p : ℝ)))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · unfold fasePrimo
    rw [h_re_arg, Complex.norm_exp_ofReal_mul_I]
  · unfold fasePrimo
    rw [h_neg_arg, h_re_arg, Complex.exp_ofReal_mul_I_conj]
theorem norma_amplitudCriticaPrimo (γ : ℝ) (p r : ℕ) :
    ‖amplitudCriticaPrimo γ p r‖ = Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) := by
  unfold amplitudCriticaPrimo
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    (fasePrimo_unitaria_y_conjugada γ p r).1, mul_one]
#print axioms fasePrimo_unitaria_y_conjugada
#print axioms norma_amplitudCriticaPrimo
end QCAL.AlturasDesdeNodosPrimos
