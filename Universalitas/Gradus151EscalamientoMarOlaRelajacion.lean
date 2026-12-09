import Mathlib
import Universalitas.Gradus149MatrizRelacionalK7
/-! II.151 — José Manuel Mota Burruezo. Adaptación modular del original.
Compilación pendiente. -/
noncomputable section
namespace QCAL.EscalamientoMarOlaRelajacionK7
open BigOperators
def Phi_7 : ℝ := (1 + Real.sqrt 7) / 2
abbrev opK7 := QCAL.MatrizRelacionalK7.opK7
def pasoRelajacion (τ : ℝ) (x : Fin 7 → ℝ) (i : Fin 7) : ℝ := x i - τ * opK7 x i
theorem escalamiento_mar_ola_ponderado (w c : ℝ) (ola : Fin 7 → ℝ)
    (h_ola : ∑ j : Fin 7, ola j = 0) :
    (∀ i : Fin 7, w * opK7 (fun _ => c) i = 0) ∧
    (∀ i : Fin 7, w * opK7 ola i = (7 * w) * ola i) := by
  constructor
  · intro i
    rw [QCAL.MatrizRelacionalK7.opK7_uniforme_cero, mul_zero]
  · intro i
    rw [QCAL.MatrizRelacionalK7.opK7_eq_seven_sub_sum, h_ola, sub_zero]
    ring
theorem brecha_heptadelica_identidad :
    7 * Phi_7 ^ 2 = 7 * Phi_7 + 21 / 2 := by
  have hs : (Real.sqrt 7)^2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold Phi_7
  nlinarith only [hs]
theorem relajacion_conserva_y_absorbe (τ : ℝ) (x ola : Fin 7 → ℝ)
    (hτ_nn : 0 ≤ τ) (hτ_cfl : 7 * τ ≤ 2)
    (h_ola : ∑ j : Fin 7, ola j = 0) :
    (∑ i : Fin 7, pasoRelajacion τ x i = ∑ i : Fin 7, x i) ∧
    (∑ i : Fin 7, (pasoRelajacion τ ola i)^2) ≤ (∑ i : Fin 7, (ola i)^2) := by
  constructor
  · unfold pasoRelajacion
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      QCAL.MatrizRelacionalK7.opK7_suma_cero, mul_zero, sub_zero]
  · have hm : ∀ i : Fin 7, pasoRelajacion τ ola i = (1 - 7*τ)*ola i := by
      intro i
      unfold pasoRelajacion
      rw [QCAL.MatrizRelacionalK7.opK7_eq_seven_sub_sum, h_ola, sub_zero]
      ring
    have hf : (1 - 7*τ)^2 ≤ 1 := by
      nlinarith [mul_nonneg hτ_nn (sub_nonneg.mpr hτ_cfl)]
    have hn : 0 ≤ ∑ i : Fin 7, (ola i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc
      (∑ i : Fin 7, (pasoRelajacion τ ola i)^2) =
          (1 - 7*τ)^2 * (∑ i : Fin 7, (ola i)^2) := by
        simp_rw [hm, mul_pow, Finset.mul_sum]
      _ ≤ 1 * (∑ i : Fin 7, (ola i)^2) := mul_le_mul_of_nonneg_right hf hn
      _ = _ := one_mul _
#print axioms escalamiento_mar_ola_ponderado
#print axioms brecha_heptadelica_identidad
#print axioms relajacion_conserva_y_absorbe
end QCAL.EscalamientoMarOlaRelajacionK7
