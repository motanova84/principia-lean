import Mathlib
/-! GRADUS II.158 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados, comentarios abreviados. Compilación pendiente.
Desigualdades deterministas, no certificación de independencia ni significancia. -/
noncomputable section
namespace QCAL.AgregacionEstadisticaSNR
open BigOperators
theorem suma_ponderada_snr_ge {ι : Type*} (S : Finset ι)
    (w s : ι → ℝ) (s_min : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, s_min ≤ s i) :
    s_min * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, w i * s i := by
  calc
    s_min * (∑ i ∈ S, w i)
        = ∑ i ∈ S, w i * s_min := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    _ ≤ ∑ i ∈ S, w i * s i := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_left (hs i hi) (hw i hi)
theorem promedio_ponderado_snr_ge {ι : Type*} (S : Finset ι)
    (w s : ι → ℝ) (s_min : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, s_min ≤ s i)
    (hW_pos : 0 < ∑ i ∈ S, w i) :
    s_min ≤ (∑ i ∈ S, w i * s i) / (∑ i ∈ S, w i) := by
  rw [le_div_iff₀ hW_pos]
  exact suma_ponderada_snr_ge S w s s_min hw hs
theorem suma_unitaria_snr_ge {ι : Type*} (S : Finset ι)
    (s : ι → ℝ) (s_min : ℝ)
    (hs : ∀ i ∈ S, s_min ≤ s i) :
    (S.card : ℝ) * s_min ≤ ∑ i ∈ S, s i := by
  have h := suma_ponderada_snr_ge S (fun _ => (1 : ℝ)) s s_min
    (fun _ _ => zero_le_one) hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  linarith
#print axioms suma_ponderada_snr_ge
#print axioms promedio_ponderado_snr_ge
#print axioms suma_unitaria_snr_ge
end QCAL.AgregacionEstadisticaSNR
