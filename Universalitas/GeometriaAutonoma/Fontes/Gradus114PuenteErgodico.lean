import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente aportada; comentarios abreviados y espacios normalizados. Candidato no compilado. Numeración del autor, distinta de algunas ampliaciones analíticas. -/
noncomputable section
namespace QCAL.PuenteGeometriaAutonomaErgodica
open Filter Topology MeasureTheory intervalIntegral Real
def gammaGeo (L : ℝ) (k : ℕ) : ℝ :=
  (((2 * k + 1 : ℕ) : ℝ) * Real.pi) / (2 * L)
def rhoGeo (L : ℝ) (k : ℕ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (gammaGeo L k : ℂ)
def garganta (rho : ℂ) : ℝ := ((rho.re - 1 / 2) * Real.goldenRatio) ^ 2
def promedioModo (γ T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, Real.cos (t * γ)
lemma gammaGeo_ne_zero (L : ℝ) (hL : 0 < L) (k : ℕ) :
    gammaGeo L k ≠ 0 := by
  unfold gammaGeo
  have hk_pos : (0 : ℝ) < (((2 * k + 1 : ℕ) : ℝ)) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2L_pos : (0 : ℝ) < 2 * L := mul_pos two_pos hL
  have h_pos : 0 < (((2 * k + 1 : ℕ) : ℝ) * Real.pi) / (2 * L) := by positivity
  exact ne_of_gt h_pos
lemma integral_cos_nonzero (γ T : ℝ) (hγ : γ ≠ 0) :
    (∫ t in (0 : ℝ)..T, Real.cos (t * γ)) = Real.sin (T * γ) / γ := by
  have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => Real.sin (x * γ) / γ) (Real.cos (t * γ)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x * γ) γ t := by
      simpa using (hasDerivAt_id t).mul_const γ
    have h2 := (Real.hasDerivAt_sin (t * γ)).comp t h1
    exact (h2.div_const γ).congr_deriv (by field_simp [hγ])
  have h_int : IntervalIntegrable (fun t : ℝ => Real.cos (t * γ)) volume 0 T :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T
  rw [integral_eq_sub_of_hasDerivAt h_deriv h_int]
  simp
lemma promedioModo_tendsto_zero (γ : ℝ) (hγ : γ ≠ 0) :
    Tendsto (fun T : ℝ => promedioModo γ T) atTop (𝓝 0) := by
  have h_upper : Tendsto (fun T : ℝ => 1 / (T * |γ|)) atTop (𝓝 0) := by
    have h_mul : Tendsto (fun T : ℝ => T * |γ|) atTop atTop :=
      tendsto_id.atTop_mul_const (abs_pos.mpr hγ)
    simpa [one_div] using tendsto_inv_atTop_zero.comp h_mul
  have h_lower : Tendsto (fun T : ℝ => -(1 / (T * |γ|))) atTop (𝓝 0) := by
    simpa using h_upper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold promedioModo
    rw [integral_cos_nonzero γ T hγ]
    have h_abs : |(1 / T) * (Real.sin (T * γ) / γ)| ≤ 1 / (T * |γ|) := by
      rw [abs_mul, abs_div, abs_div, abs_one, abs_of_pos hT]
      calc
        1 / T * (|Real.sin (T * γ)| / |γ|) ≤ 1 / T * (1 / |γ|) := by
          gcongr
          exact Real.abs_sin_le_one (T * γ)
        _ = 1 / (T * |γ|) := by ring
    exact (abs_le.mp h_abs).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold promedioModo
    rw [integral_cos_nonzero γ T hγ]
    have h_abs : |(1 / T) * (Real.sin (T * γ) / γ)| ≤ 1 / (T * |γ|) := by
      rw [abs_mul, abs_div, abs_div, abs_one, abs_of_pos hT]
      calc
        1 / T * (|Real.sin (T * γ)| / |γ|) ≤ 1 / T * (1 / |γ|) := by
          gcongr
          exact Real.abs_sin_le_one (T * γ)
        _ = 1 / (T * |γ|) := by ring
    exact (abs_le.mp h_abs).2
theorem geometria_garganta_implica_plomada_y_ergodicidad
    (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (rhoGeo L k).re = (1 / 2 : ℝ) ∧
    garganta (rhoGeo L k) = 0 ∧
    (1 : ℂ) - starRingEnd ℂ (rhoGeo L k) = rhoGeo L k ∧
    Tendsto (fun T : ℝ => promedioModo (gammaGeo L k) T) atTop (𝓝 0) := by
  have hre : (rhoGeo L k).re = (1 / 2 : ℝ) := by
    unfold rhoGeo
    simp
  have hgarg : garganta (rhoGeo L k) = 0 := by
    unfold garganta
    rw [hre]
    ring
  have hrefl : (1 : ℂ) - starRingEnd ℂ (rhoGeo L k) = rhoGeo L k := by
    unfold rhoGeo
    have h_conj :
        starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * (gammaGeo L k : ℂ)) =
          (1 / 2 : ℂ) - Complex.I * (gammaGeo L k : ℂ) := by
      simp [map_add, map_mul, Complex.conj_I, conj_ofReal, sub_eq_add_neg]
    rw [h_conj]
    ring
  have herg : Tendsto (fun T : ℝ => promedioModo (gammaGeo L k) T) atTop (𝓝 0) :=
    promedioModo_tendsto_zero (gammaGeo L k) (gammaGeo_ne_zero L hL k)
  exact ⟨hre, hgarg, hrefl, herg⟩
#print axioms geometria_garganta_implica_plomada_y_ergodicidad
end QCAL.PuenteGeometriaAutonomaErgodica
