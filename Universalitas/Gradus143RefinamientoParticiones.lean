import Mathlib
/-! GRADUS II.143 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.RefinamientoParticionesContinuo
theorem refinamiento_monotono_volumen (M_fino M_grueso vol : ℝ)
    (h_ref : M_fino ≤ M_grueso)
    (h_vol : 0 ≤ vol) :
    M_fino * vol ≤ M_grueso * vol := by
  exact mul_le_mul_of_nonneg_right h_ref h_vol
theorem desviacion_integral_heredada (I_cont S_disc M_fino M_grueso vol : ℝ)
    (h_aprox : |I_cont - S_disc| ≤ M_fino * vol)
    (h_ref : M_fino ≤ M_grueso)
    (h_vol : 0 ≤ vol) :
    |I_cont - S_disc| ≤ M_grueso * vol := by
  exact le_trans h_aprox (refinamiento_monotono_volumen M_fino M_grueso vol h_ref h_vol)
theorem cadena_refinamiento_tres_niveles (M₂ M₁ M₀ vol : ℝ)
    (h21 : M₂ ≤ M₁)
    (h10 : M₁ ≤ M₀)
    (h_vol : 0 ≤ vol) :
    M₂ * vol ≤ M₁ * vol ∧ M₁ * vol ≤ M₀ * vol := by
  exact ⟨refinamiento_monotono_volumen M₂ M₁ vol h21 h_vol,
         refinamiento_monotono_volumen M₁ M₀ vol h10 h_vol⟩
#print axioms refinamiento_monotono_volumen
#print axioms desviacion_integral_heredada
#print axioms cadena_refinamiento_tres_niveles
end QCAL.RefinamientoParticionesContinuo
