import Mathlib

/-! GRADUS II.141 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente.
La estimación local de cuadratura es una hipótesis. -/

noncomputable section

namespace QCAL.AcumulacionDiscretizacionMultiTramo

open BigOperators

theorem norm_list_sum_le_sum_norm (errores : List ℂ) :
    ‖errores.sum‖ ≤ (errores.map norm).sum := by
  induction errores with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.sum_cons, List.map_cons]
      calc
        ‖hd + tl.sum‖ ≤ ‖hd‖ + ‖tl.sum‖ := norm_add_le hd tl.sum
        _ ≤ ‖hd‖ + (tl.map norm).sum := add_le_add_left ih ‖hd‖

theorem sum_sq_pasos_le_max_mul_sum {ι : Type*} (S : Finset ι)
    (h_seg : ι → ℝ) (h_max : ℝ)
    (h_bounds : ∀ k ∈ S, 0 ≤ h_seg k ∧ h_seg k ≤ h_max) :
    (∑ k ∈ S, (h_seg k) ^ 2) ≤ h_max * (∑ k ∈ S, h_seg k) := by
  calc
    (∑ k ∈ S, (h_seg k) ^ 2)
        ≤ ∑ k ∈ S, h_max * h_seg k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases h_bounds k hk with ⟨h_nn, h_le⟩
          have h_sq : (h_seg k) ^ 2 = h_seg k * h_seg k := sq (h_seg k)
          rw [h_sq]
          exact mul_le_mul_of_nonneg_right h_le h_nn
    _ = h_max * (∑ k ∈ S, h_seg k) := by
          rw [← Finset.mul_sum]

theorem error_cuadratura_global_le {ι : Type*} (S : Finset ι)
    (err h_seg : ι → ℝ) (C h_max : ℝ)
    (hC : 0 ≤ C)
    (h_bounds : ∀ k ∈ S, 0 ≤ h_seg k ∧ h_seg k ≤ h_max)
    (h_local : ∀ k ∈ S, err k ≤ C * (h_seg k) ^ 2) :
    (∑ k ∈ S, err k) ≤ C * h_max * (∑ k ∈ S, h_seg k) := by
  calc
    (∑ k ∈ S, err k)
        ≤ ∑ k ∈ S, C * (h_seg k) ^ 2 := Finset.sum_le_sum h_local
    _ = C * (∑ k ∈ S, (h_seg k) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ C * (h_max * (∑ k ∈ S, h_seg k)) :=
          mul_le_mul_of_nonneg_left (sum_sq_pasos_le_max_mul_sum S h_seg h_max h_bounds) hC
    _ = C * h_max * (∑ k ∈ S, h_seg k) := by ring

#print axioms norm_list_sum_le_sum_norm
#print axioms sum_sq_pasos_le_max_mul_sum
#print axioms error_cuadratura_global_le

end QCAL.AcumulacionDiscretizacionMultiTramo
