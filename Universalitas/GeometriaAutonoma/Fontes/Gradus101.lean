import Mathlib
/- Autor: José Manuel Mota Burruezo. Fuente de conversación, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.GeometriaAutonomaMetrica
open Real
def g_uu (v : ℝ) : ℝ := Real.exp (-v)
def g_vv (_v : ℝ) : ℝ := 1
def g_zz (Φ v : ℝ) : ℝ := Φ ^ 2 * Real.exp (-v)
def detG (Φ v : ℝ) : ℝ := g_uu v * g_vv v * g_zz Φ v
def peso_u (v : ℝ) : ℝ := Real.exp v
def peso_v (_v : ℝ) : ℝ := 1
def peso_z (Φ v : ℝ) : ℝ := Φ⁻¹ ^ 2 * Real.exp v
theorem determinante_metrico_y_positividad (v : ℝ) :
    detG Real.goldenRatio v = Real.goldenRatio ^ 2 * Real.exp (-2 * v) ∧
    0 < detG Real.goldenRatio v ∧
    0 < Real.sqrt (detG Real.goldenRatio v) := by
  have h_det : detG Real.goldenRatio v = Real.goldenRatio ^ 2 * Real.exp (-2 * v) := by
    unfold detG g_uu g_vv g_zz
    have hexp : Real.exp (-v) * (Real.goldenRatio ^ 2 * Real.exp (-v)) =
        Real.goldenRatio ^ 2 * Real.exp (-2 * v) := by
      have hsum : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-v) * 1 * (Real.goldenRatio ^ 2 * Real.exp (-v))
            = Real.goldenRatio ^ 2 * (Real.exp (-v) * Real.exp (-v)) := by ring
        _ = Real.goldenRatio ^ 2 * Real.exp (-2 * v) := by rw [hsum]
    exact hexp
  have h_phi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h_pos : 0 < detG Real.goldenRatio v := by
    rw [h_det]
    positivity
  exact ⟨h_det, h_pos, Real.sqrt_pos.mpr h_pos⟩
theorem inversion_metrica_direcciones (v : ℝ) :
    g_uu v * peso_u v = 1 ∧
    g_vv v * peso_v v = 1 ∧
    g_zz Real.goldenRatio v * peso_z Real.goldenRatio v = 1 := by
  have h_phi_ne : Real.goldenRatio ≠ 0 := ne_of_gt Real.goldenRatio_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold g_uu peso_u
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · unfold g_vv peso_v
    ring
  · unfold g_zz peso_z
    have h_exp : Real.exp (-v) * Real.exp v = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h_phi : Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ 2 = 1 := by
      field_simp [h_phi_ne]
    calc
      Real.goldenRatio ^ 2 * Real.exp (-v) * (Real.goldenRatio⁻¹ ^ 2 * Real.exp v)
          = (Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ 2) * (Real.exp (-v) * Real.exp v) := by
            ring
      _ = 1 * 1 := by rw [h_phi, h_exp]
      _ = 1 := one_mul 1
#print axioms determinante_metrico_y_positividad
#print axioms inversion_metrica_direcciones
end QCAL.GeometriaAutonomaMetrica
