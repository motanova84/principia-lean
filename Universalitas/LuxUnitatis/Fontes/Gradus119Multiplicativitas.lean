import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.MultiplicatividadLuzNodosPrimos
open BigOperators
def vNodo (n : ℕ) : ℝ := Real.log (n : ℝ)
def amplitudCritica (γ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (vNodo n : ℂ)))
theorem camino_luminico_y_amplitud_multiplicativa
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (γ : ℝ) :
    vNodo (p * q) = vNodo p + vNodo q ∧
    amplitudCritica γ (p * q) = amplitudCritica γ p * amplitudCritica γ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hv_add : vNodo (p * q) = vNodo p + vNodo q := by
    unfold vNodo
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
  refine ⟨hv_add, ?_⟩
  unfold amplitudCritica
  rw [hv_add]
  push_cast
  have h_dist :
      -(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * ((vNodo p : ℂ) + (vNodo q : ℂ))) =
        (-(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (vNodo p : ℂ))) +
        (-(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (vNodo q : ℂ))) := by ring
  rw [h_dist, Complex.exp_add]
theorem norma_y_producto_finito_nodos (S : Finset ℕ) (γ : ℝ) :
    (∀ n : ℕ, ‖amplitudCritica γ n‖ = Real.exp (-(vNodo n) / 2)) ∧
    (∏ p ∈ S, amplitudCritica γ p) =
      Complex.exp (-(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * ∑ p ∈ S, (vNodo p : ℂ))) := by
  refine ⟨fun n => ?_, ?_⟩
  · unfold amplitudCritica
    have h_split :
        -(((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (vNodo n : ℂ)) =
          (((-(vNodo n) / 2 : ℝ) : ℂ)) + (((-(γ * vNodo n) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h_split, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · unfold amplitudCritica
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.mul_sum]
#print axioms camino_luminico_y_amplitud_multiplicativa
#print axioms norma_y_producto_finito_nodos
end QCAL.MultiplicatividadLuzNodosPrimos
