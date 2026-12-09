import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente aportada; comentarios abreviados y espacios normalizados. Candidato no compilado. Numeración del autor, distinta de algunas ampliaciones analíticas. -/
noncomputable section
namespace QCAL.CorrespondenciaCanalCeroLineaCritica
def potencialCanalCero (_v : ℝ) : ℝ := 1 / 4
def autovalorCanalCero (γ : ℝ) : ℝ := potencialCanalCero 0 + γ ^ 2
def sCanalCero (γ : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
def garganta (s : ℂ) : ℝ := ((s.re - 1 / 2) * Real.goldenRatio) ^ 2
theorem canal_cero_realiza_identidad_critica (γ : ℝ) :
    sCanalCero γ * ((1 : ℂ) - sCanalCero γ) = ((autovalorCanalCero γ : ℝ) : ℂ) ∧
    (sCanalCero γ).re = (1 / 2 : ℝ) ∧
    garganta (sCanalCero γ) = 0 ∧
    (1 : ℂ) - starRingEnd ℂ (sCanalCero γ) = sCanalCero γ := by
  have h_prod :
      sCanalCero γ * ((1 : ℂ) - sCanalCero γ) = ((autovalorCanalCero γ : ℝ) : ℂ) := by
    unfold sCanalCero autovalorCanalCero potencialCanalCero
    have h_i_sq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) *
          ((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)))
          = (1 / 4 : ℂ) - Complex.I * Complex.I * ((γ : ℂ) * (γ : ℂ)) := by ring
      _ = (1 / 4 : ℂ) - (-1) * ((γ : ℂ) * (γ : ℂ)) := by rw [h_i_sq]
      _ = (((1 / 4 + γ ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
  have h_re : (sCanalCero γ).re = (1 / 2 : ℝ) := by
    unfold sCanalCero
    simp
  have h_garg : garganta (sCanalCero γ) = 0 := by
    unfold garganta
    rw [h_re]
    ring
  have h_refl : (1 : ℂ) - starRingEnd ℂ (sCanalCero γ) = sCanalCero γ := by
    unfold sCanalCero
    have h_conj :
        starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) =
          (1 / 2 : ℂ) - Complex.I * (γ : ℂ) := by
      simp [map_add, map_mul, Complex.conj_I, conj_ofReal, sub_eq_add_neg]
    rw [h_conj]
    ring
  exact ⟨h_prod, h_re, h_garg, h_refl⟩
#print axioms canal_cero_realiza_identidad_critica
end QCAL.CorrespondenciaCanalCeroLineaCritica
