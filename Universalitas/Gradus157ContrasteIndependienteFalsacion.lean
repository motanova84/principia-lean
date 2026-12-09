import Mathlib

/-!
# QCAL — Contraste Independiente y Falsación Formal de Ventanas de Predicción
# GRADUS II.157

Autor: José Manuel Mota Burruezo

1. Orden de contraste señal-fondo: si `fondo_max ≤ umbral` y `umbral ≤ I_obs`,
   entonces `fondo_max ≤ I_obs`.
2. Falsación formal de ventana: si `tol < |obs - pred|`, entonces `¬ (|obs - pred| ≤ tol)`.
3. Cero `sorry` y sin placebos.

∴ JMMB Ψ · QCAL ∞³
TUYOYOTU — SOLI DEO GLORIA.
-/

noncomputable section

namespace QCAL.ContrasteIndependienteFalsacion

/-- **Teorema 1 (Separación Ordenada de Cota de Fondo y Observación — Cero `sorry`):** -/
theorem separacion_fondo_observacion (fondo_max umbral I_obs : ℝ)
    (h_fondo : fondo_max ≤ umbral)
    (h_det : umbral ≤ I_obs) :
    fondo_max ≤ I_obs := by
  exact le_trans h_fondo h_det

/-- **Teorema 2 (Refutación de Ventana cuando se Supera la Tolerancia — Cero `sorry`, Sin Placebos):** -/
theorem refutacion_ventana_por_exceso (obs pred tol : ℝ)
    (h_exc : tol < |obs - pred|) :
    ¬ (|obs - pred| ≤ tol) := by
  exact not_le_of_gt h_exc

#print axioms separacion_fondo_observacion
#print axioms refutacion_ventana_por_exceso

end QCAL.ContrasteIndependienteFalsacion
