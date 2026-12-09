import Mathlib
noncomputable section
namespace QCAL.Gradus084Spectral
open InnerProductSpace BigOperators
abbrev HilbertL2 := lp (fun _ : ℕ => ℂ) 2
def faseUnitaria (γ t : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (γ : ℂ))
lemma norm_faseUnitaria_eq_one (γ t : ℝ) : ‖faseUnitaria γ t‖ = 1 := by
  unfold faseUnitaria
  have h : -Complex.I * (t : ℂ) * (γ : ℂ) = ((-(t*γ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
def U_tiempo (γ : ℕ → ℝ) (t : ℝ) (u : HilbertL2) : HilbertL2 :=
  ⟨fun k => faseUnitaria (γ k) t * u k, by
    refine u.2.of_norm_le fun k => ?_
    rw [norm_mul, norm_faseUnitaria_eq_one, one_mul]⟩
lemma conj_mul_self_eq_norm_sq_complex (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
theorem funcional_espectral_temporal_L2 (γ : ℕ → ℝ) (t : ℝ) (u : HilbertL2) :
    ⟪u, U_tiempo γ t u⟫_ℂ = ∑' k, faseUnitaria (γ k) t * ((‖u k‖^2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change starRingEnd ℂ (u k) * (faseUnitaria (γ k) t * u k) = _
  calc
    _ = faseUnitaria (γ k) t * (starRingEnd ℂ (u k) * u k) := by ring
    _ = _ := by rw [conj_mul_self_eq_norm_sq_complex]
theorem traza_modal_truncada_U_tiempo (γ : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ⟪lp.single 2 k (1 : ℂ), U_tiempo γ t (lp.single 2 k (1 : ℂ))⟫_ℂ) =
    ∑ k ∈ Finset.range N, faseUnitaria (γ k) t := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [funcional_espectral_temporal_L2, tsum_eq_single k]
  · simp
  · intro j hj
    simp [lp.single_apply, hj]
#print axioms funcional_espectral_temporal_L2
#print axioms traza_modal_truncada_U_tiempo
end QCAL.Gradus084Spectral
