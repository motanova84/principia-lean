import Mathlib

/-!
# QCAL — CONFLUENTIA MAGNA: Holonomía Triangular Plana y Cierre de Ciclo
# GRADUS II.137

Autor: José Manuel Mota Burruezo
Fuente aportada por el autor; cuerpos de prueba preservados.
Compilación pendiente.
-/

noncomputable section

namespace QCAL.HolonomiaTriangularPlana

theorem transporte_ciclo_triangular_invariante
    (w z_ij z_jk z_ki : ℂ)
    (h_hol : z_ij * z_jk * z_ki = 1) :
    w * (z_ij * z_jk * z_ki) = w := by
  rw [h_hol, mul_one]

theorem cierre_ciclo_triangular_conjunto
    (z_em_1 z_esp_1 z_em_2 z_esp_2 z_em_3 z_esp_3 : ℂ)
    (h1 : z_em_1 * z_esp_1 = 1)
    (h2 : z_em_2 * z_esp_2 = 1)
    (h3 : z_em_3 * z_esp_3 = 1) :
    (z_em_1 * z_esp_1) * (z_em_2 * z_esp_2) * (z_em_3 * z_esp_3) = 1 := by
  rw [h1, h2, h3, one_mul, one_mul]

#print axioms transporte_ciclo_triangular_invariante
#print axioms cierre_ciclo_triangular_conjunto

end QCAL.HolonomiaTriangularPlana
