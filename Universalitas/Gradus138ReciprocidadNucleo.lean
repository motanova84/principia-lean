import Mathlib
/-! GRADUS II.138 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba del autor preservados; comentarios abreviados.
Compilación pendiente. No formaliza aún multiplicidades ni la identidad global de energía. -/
noncomputable section
namespace QCAL.ReciprocidadNucleoSeparacion
open BigOperators
theorem reciprocidad_unitaria_arista (z_ij z_ji : ℂ)
    (h_norm : ‖z_ij‖ = 1)
    (h_conj : z_ji = starRingEnd ℂ z_ij) :
    ‖z_ji‖ = 1 ∧ z_ij * z_ji = ((‖z_ij‖ ^ 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [h_conj, Complex.norm_conj, h_norm]
  · rw [h_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem nucleo_anula_diferencias_arista {ι : Type*} (s : Finset ι)
    (u : ι → ℂ) (z : ι → ι → ℂ) (i : ι)
    (h_ker : ∀ j ∈ s, u i = z i j * u j) :
    (∑ j ∈ s, (u i - z i j * u j)) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [h_ker j hj, sub_self]
theorem separacion_espectral_mar_ola (c : ℝ) (ola : Fin 7 → ℝ)
    (h_ola : ∑ j : Fin 7, ola j = 0) :
    let mar : Fin 7 → ℝ := fun _ => c
    (∀ i : Fin 7, 7 * mar i - ∑ j : Fin 7, mar j = 0) ∧
    (∀ i : Fin 7, (7 * ola i - ∑ j : Fin 7, ola j) - (7 * mar i - ∑ j : Fin 7, mar j) = 7 * ola i) := by
  intro mar
  refine ⟨fun i => ?_, fun i => ?_⟩
  · dsimp [mar]
    simp [nsmul_eq_mul]
  · dsimp [mar]
    rw [h_ola]
    simp [nsmul_eq_mul]
#print axioms reciprocidad_unitaria_arista
#print axioms nucleo_anula_diferencias_arista
#print axioms separacion_espectral_mar_ola
end QCAL.ReciprocidadNucleoSeparacion
