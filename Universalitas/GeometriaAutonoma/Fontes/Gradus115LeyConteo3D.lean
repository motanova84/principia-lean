import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente aportada; comentarios abreviados y espacios normalizados. Candidato no compilado. Numeración del autor, distinta de algunas ampliaciones analíticas. -/
noncomputable section
namespace QCAL.LeyConteoOperador3D
open Real
def gammaCanalCero (L : ℝ) (k : ℕ) : ℝ :=
  (((2 * k + 1 : ℕ) : ℝ) * Real.pi) / (2 * L)
def autovalorCanalCero (γ : ℝ) : ℝ := 1 / 4 + γ ^ 2
theorem cota_autovalor_iff_exceso_cuadratico (L Λ : ℝ) (k : ℕ) :
    autovalorCanalCero (gammaCanalCero L k) ≤ Λ ↔
      (gammaCanalCero L k) ^ 2 ≤ Λ - 1 / 4 := by
  unfold autovalorCanalCero
  constructor <;> intro h <;> linarith
theorem monotonia_corte_conteo (L Λ₁ Λ₂ : ℝ) (k : ℕ)
    (h_le : autovalorCanalCero (gammaCanalCero L k) ≤ Λ₁)
    (h_cut : Λ₁ ≤ Λ₂) :
    autovalorCanalCero (gammaCanalCero L k) ≤ Λ₂ :=
  le_trans h_le h_cut
#print axioms cota_autovalor_iff_exceso_cuadratico
#print axioms monotonia_corte_conteo
end QCAL.LeyConteoOperador3D
