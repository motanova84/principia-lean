import Mathlib
/-! GRADUS II.144 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados; comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.ConfluentiaProyectivaHolonomica
open Real
theorem coincidencia_proyectiva_diferencia_cero {α_sp : Type*} [AddCommGroup α_sp]
    (π_α π_δζ : α_sp) (h_coinc : π_α = π_δζ) :
    π_α - π_δζ = 0 := by
  rw [h_coinc, sub_self]
theorem constante_proyectiva_pos_y_ne_zero (α δζ : ℝ)
    (hα : 0 < α) (hδ : 0 < δζ) :
    0 < α * δζ ∧ α * δζ ≠ 0 := by
  have h_pos : 0 < α * δζ := mul_pos hα hδ
  exact ⟨h_pos, ne_of_gt h_pos⟩
theorem cierre_holonomico_dos_pi_n (n : ℤ) :
    Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ))) = 1 := by
  have h_arg :
      Complex.I * (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) =
        (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h_arg]
  exact Complex.exp_int_mul_two_pi_mul_I n
#print axioms coincidencia_proyectiva_diferencia_cero
#print axioms constante_proyectiva_pos_y_ne_zero
#print axioms cierre_holonomico_dos_pi_n
end QCAL.ConfluentiaProyectivaHolonomica
