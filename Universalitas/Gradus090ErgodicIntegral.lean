import Mathlib

/-!
# QCAL — Decaimiento Ergódico Asintótico en T → ∞ para Alturas No Nulas γ ≠ 0
# GRADUS II.090
Autor: José Manuel Mota Burruezo
Fuente aportada en conversación; compilación pendiente de certificación.
-/

noncomputable section

namespace QCAL.DecaimientoErgodicoAsintotico

open Filter Topology MeasureTheory intervalIntegral

def promedioErgodicoModo (γ T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, Real.cos (t * γ)

lemma integral_cos_modo_individual (γ T : ℝ) :
    (γ = 0 → (∫ t in (0 : ℝ)..T, Real.cos (t * γ)) = T) ∧
    (γ ≠ 0 → (∫ t in (0 : ℝ)..T, Real.cos (t * γ)) = Real.sin (T * γ) / γ) := by
  refine ⟨?_, ?_⟩
  · intro hγ
    simp [hγ]
  · intro hγ
    have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => Real.sin (x * γ) / γ) (Real.cos (t * γ)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x * γ) γ t := by
        simpa using (hasDerivAt_id t).mul_const γ
      have h2 := (Real.hasDerivAt_sin (t * γ)).comp t h1
      have h3 := h2.div_const γ
      refine h3.congr_deriv ?_
      field_simp [hγ]
    have h_int_cos : IntervalIntegrable (fun t : ℝ => Real.cos (t * γ)) volume 0 T :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T
    rw [integral_eq_sub_of_hasDerivAt h_deriv h_int_cos]
    simp

theorem promedioErgodicoModo_estacionario_y_cota (γ T : ℝ) (hT : 0 < T) :
    (γ = 0 → promedioErgodicoModo γ T = 1) ∧
    (γ ≠ 0 → |promedioErgodicoModo γ T| ≤ 1 / (T * |γ|)) := by
  refine ⟨?_, ?_⟩
  · intro hγ
    unfold promedioErgodicoModo
    rw [(integral_cos_modo_individual γ T).1 hγ]
    field_simp [ne_of_gt hT]
  · intro hγ
    unfold promedioErgodicoModo
    rw [(integral_cos_modo_individual γ T).2 hγ]
    have hT_abs : |T| = T := abs_of_pos hT
    have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
    have h_sin_le : |Real.sin (T * γ)| ≤ 1 := Real.abs_sin_le_one (T * γ)
    rw [abs_mul, abs_div, abs_div, abs_one, hT_abs]
    calc
      1 / T * (|Real.sin (T * γ)| / |γ|)
          ≤ 1 / T * (1 / |γ|) := by gcongr
      _ = 1 / (T * |γ|) := by ring

theorem promedioErgodicoModo_tendsto_zero (γ : ℝ) (hγ : γ ≠ 0) :
    Tendsto (fun T : ℝ => promedioErgodicoModo γ T) atTop (𝓝 0) := by
  have h_upper : Tendsto (fun T : ℝ => 1 / (T * |γ|)) atTop (𝓝 0) := by
    have h_mul : Tendsto (fun T : ℝ => T * |γ|) atTop atTop :=
      tendsto_id.atTop_mul_const (abs_pos.mpr hγ)
    simpa [one_div] using tendsto_inv_atTop_zero.comp h_mul
  have h_lower : Tendsto (fun T : ℝ => -(1 / (T * |γ|))) atTop (𝓝 0) := by
    simpa using h_upper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h_abs := (promedioErgodicoModo_estacionario_y_cota γ T hT).2 hγ
    exact (abs_le.mp h_abs).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h_abs := (promedioErgodicoModo_estacionario_y_cota γ T hT).2 hγ
    exact (abs_le.mp h_abs).2

#print axioms promedioErgodicoModo_estacionario_y_cota
#print axioms promedioErgodicoModo_tendsto_zero
end QCAL.DecaimientoErgodicoAsintotico
