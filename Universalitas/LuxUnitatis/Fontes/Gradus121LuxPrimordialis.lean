import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.LuxPrimordialis
open Real
def longitudPotencia (p r : ℕ) : ℝ := (r : ℝ) * Real.log (p : ℝ)
def factorAmplitudPotencia (p r : ℕ) : ℝ := Real.exp (-(longitudPotencia p r) / 2)
def pesoAritmetico (p r : ℕ) : ℝ :=
  Real.log (p : ℝ) / Real.exp (longitudPotencia p r / 2)
theorem longitud_y_factor_potencia_prima (p r : ℕ) (hp : 0 < p) :
    Real.log ((p : ℝ) ^ r) = longitudPotencia p r ∧
    factorAmplitudPotencia p r * Real.exp (longitudPotencia p r / 2) = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  refine ⟨?_, ?_⟩
  · unfold longitudPotencia
    rw [Real.log_pow]
    ring
  · unfold factorAmplitudPotencia
    rw [← Real.exp_add]
    have h0 : -(longitudPotencia p r) / 2 + longitudPotencia p r / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
theorem factorAmplitudPotencia_cotas (p r : ℕ) (hp : 1 ≤ p) :
    0 < factorAmplitudPotencia p r ∧ factorAmplitudPotencia p r ≤ 1 := by
  unfold factorAmplitudPotencia longitudPotencia
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge_one
  have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have h_exp_le_zero : -((r : ℝ) * Real.log (p : ℝ)) / 2 ≤ 0 := by nlinarith
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr h_exp_le_zero⟩
#print axioms longitud_y_factor_potencia_prima
#print axioms factorAmplitudPotencia_cotas
end QCAL.LuxPrimordialis
