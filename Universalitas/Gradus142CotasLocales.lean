import Mathlib
/-! GRADUS II.142 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.CotasLocalesConvergenciaIntegral
open BigOperators
theorem existencia_cota_local_producto (c_T c_F : ℝ)
    (hT : 0 ≤ c_T) (hF : 0 ≤ c_F) :
    ∃ c_loc : ℝ, 0 ≤ c_loc ∧ c_T * c_F ≤ c_loc := by
  refine ⟨c_T * c_F, mul_nonneg hT hF, le_rfl⟩
theorem dominacion_integral_discretizada {ι : Type*} (S : Finset ι)
    (f g : ι → ℝ)
    (h_dom : ∀ k ∈ S, 0 ≤ f k ∧ f k ≤ g k) :
    0 ≤ (∑ k ∈ S, f k) ∧ (∑ k ∈ S, f k) ≤ (∑ k ∈ S, g k) := by
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun k hk => (h_dom k hk).1
  · exact Finset.sum_le_sum fun k hk => (h_dom k hk).2
#print axioms existencia_cota_local_producto
#print axioms dominacion_integral_discretizada
end QCAL.CotasLocalesConvergenciaIntegral
