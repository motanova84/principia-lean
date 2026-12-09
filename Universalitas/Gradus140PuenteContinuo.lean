import Mathlib

/-! GRADUS II.140 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados.
Compilación pendiente. Presupuesto algebraico, no estimación diferencial derivada. -/

noncomputable section

namespace QCAL.PuenteContinuoTorsion

structure PuenteContinuo where
  disc : ℝ
  torsion : ℝ
  regularidad : ℝ

def errorTotal (P : PuenteContinuo) : ℝ :=
  P.disc + P.torsion + P.regularidad

theorem errorTotal_no_negativo (P : PuenteContinuo)
    (h_disc : 0 ≤ P.disc)
    (h_tor : 0 ≤ P.torsion)
    (h_reg : 0 ≤ P.regularidad) :
    0 ≤ errorTotal P := by
  unfold errorTotal
  linarith

theorem cota_axial_por_torsion (P : PuenteContinuo) (cota_dT cota_F : ℝ)
    (h_base : 0 ≤ P.disc + P.regularidad)
    (h_tor : cota_dT * cota_F ≤ P.torsion) :
    cota_dT * cota_F ≤ errorTotal P := by
  unfold errorTotal
  linarith

#print axioms errorTotal_no_negativo
#print axioms cota_axial_por_torsion

end QCAL.PuenteContinuoTorsion
