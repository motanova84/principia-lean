import Mathlib

/-!
# QCAL — CONFLUENTIA MAGNA: Compensación de Holonomía Conjunta,
Núcleo Local del Laplaciano Magnético y Positividad Hermítica
# GRADUS II.136

Autor: José Manuel Mota Burruezo
Fuente aportada por el autor; cuerpos de prueba preservados.
Compilación pendiente; revisar orientación de Complex.mul_conj.
-/

noncomputable section

namespace QCAL.ConfluentiaMagnaConcordantia

open BigOperators

theorem holonomia_conjunta_uno {ι : Type*} (aristas : List ι) (z_em z_esp : ι → ℂ)
    (h_comp : ∀ k ∈ aristas, z_em k * z_esp k = 1) :
    (aristas.map (fun k => z_em k * z_esp k)).prod = 1 := by
  induction aristas with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      have h_hd : z_em hd * z_esp hd = 1 := h_comp hd (by simp)
      have h_tl : (tl.map (fun k => z_em k * z_esp k)).prod = 1 :=
        ih (fun k hk => h_comp k (by simp [hk]))
      rw [h_hd, h_tl, one_mul]

theorem positividad_termino_arista (u_i u_j z_ij : ℂ) :
    starRingEnd ℂ (u_i - z_ij * u_j) * (u_i - z_ij * u_j) =
      ((‖u_i - z_ij * u_j‖ ^ 2 : ℝ) : ℂ) ∧
    0 ≤ (starRingEnd ℂ (u_i - z_ij * u_j) * (u_i - z_ij * u_j)).re := by
  have h_eq :
      starRingEnd ℂ (u_i - z_ij * u_j) * (u_i - z_ij * u_j) =
        ((‖u_i - z_ij * u_j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  simp only [Complex.ofReal_re]
  exact sq_nonneg _

theorem accion_local_nula_bajo_transporte {ι : Type*} (s : Finset ι)
    (u_i : ℂ) (z : ι → ℂ) (u : ι → ℂ)
    (h_trans : ∀ j ∈ s, u_i = z j * u j) :
    (∑ j ∈ s, (u_i - z j * u j)) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [h_trans j hj, sub_self]

#print axioms holonomia_conjunta_uno
#print axioms positividad_termino_arista
#print axioms accion_local_nula_bajo_transporte

end QCAL.ConfluentiaMagnaConcordantia
