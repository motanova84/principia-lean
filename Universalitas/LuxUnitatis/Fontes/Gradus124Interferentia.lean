import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.InterferenciaMultinodoWeil
open Real BigOperators
def fasePrimo (γ : ℝ) (p r : ℕ) : ℂ :=
  Complex.exp (Complex.I * (γ : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))
def pesoWeil (p r : ℕ) : ℝ :=
  Real.log (p : ℝ) * Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2)
def terminoWeil (γ : ℝ) (p r : ℕ) : ℂ :=
  ((pesoWeil p r : ℝ) : ℂ) * fasePrimo γ p r
theorem interferencia_dual_coseno (γ : ℝ) (p r : ℕ) :
    (fasePrimo γ p r + fasePrimo (-γ) p r) / 2 =
      ((Real.cos (γ * ((r : ℝ) * Real.log (p : ℝ))) : ℝ) : ℂ) := by
  unfold fasePrimo
  set θ : ℝ := γ * ((r : ℝ) * Real.log (p : ℝ))
  have h1 :
      Complex.I * (γ : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
        (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  have h2 :
      Complex.I * ((-γ : ℝ) : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
        -(θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  rw [h1, h2, Complex.cos]
  push_cast
  ring
theorem cota_triangular_superposicion_finita
    (P : Finset ℕ) (R : ℕ) (γ : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    ‖∑ p ∈ P, ∑ r ∈ Finset.Icc 1 R, terminoWeil γ p r‖ ≤
      ∑ p ∈ P, ∑ r ∈ Finset.Icc 1 R, pesoWeil p r := by
  have h_norm_term : ∀ p ∈ P, ∀ r ∈ Finset.Icc 1 R, ‖terminoWeil γ p r‖ = pesoWeil p r := by
    intro p hp r _
    unfold terminoWeil fasePrimo
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (hP p hp)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have hpeso_nn : 0 ≤ pesoWeil p r := mul_nonneg hlog_nn (Real.exp_pos _).le
    have h_arg :
        Complex.I * (γ : ℂ) * ((((r : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
          (((γ * ((r : ℝ) * Real.log (p : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpeso_nn, h_arg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    ‖∑ p ∈ P, ∑ r ∈ Finset.Icc 1 R, terminoWeil γ p r‖
        ≤ ∑ p ∈ P, ‖∑ r ∈ Finset.Icc 1 R, terminoWeil γ p r‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P, ∑ r ∈ Finset.Icc 1 R, ‖terminoWeil γ p r‖ := by
        refine Finset.sum_le_sum fun p _ => norm_sum_le _ _
    _ = ∑ p ∈ P, ∑ r ∈ Finset.Icc 1 R, pesoWeil p r := by
        refine Finset.sum_congr rfl fun p hp => ?_
        refine Finset.sum_congr rfl fun r hr => h_norm_term p hp r hr
#print axioms interferencia_dual_coseno
#print axioms cota_triangular_superposicion_finita
end QCAL.InterferenciaMultinodoWeil
