import Mathlib
/-! GRADUS II.154 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba preservados, comentarios abreviados. Compilación pendiente. -/
noncomputable section
namespace QCAL.CotaBilinealQuinceCiclos
open BigOperators
theorem cota_bilineal_quince_ciclos (A : Fin 15 → Fin 15 → ℝ) (x y : Fin 15 → ℝ)
    (S_fila M_x M_y : ℝ)
    (hS_nn : 0 ≤ S_fila)
    (hMx_nn : 0 ≤ M_x)
    (hMy_nn : 0 ≤ M_y)
    (h_fila : ∀ c : Fin 15, (∑ d : Fin 15, |A c d|) ≤ S_fila)
    (hx : ∀ d : Fin 15, |x d| ≤ M_x)
    (hy : ∀ c : Fin 15, |y c| ≤ M_y) :
    |(∑ c : Fin 15, ∑ d : Fin 15, y c * A c d * x d)| ≤ 15 * S_fila * M_y * M_x := by
  have h_fila_term : ∀ c : Fin 15,
      (∑ d : Fin 15, |A c d| * |x d|) ≤ S_fila * M_x := by
    intro c
    calc
      (∑ d : Fin 15, |A c d| * |x d|)
          ≤ ∑ d : Fin 15, |A c d| * M_x := by
            refine Finset.sum_le_sum fun d _ => ?_
            exact mul_le_mul_of_nonneg_left (hx d) (abs_nonneg _)
      _ = (∑ d : Fin 15, |A c d|) * M_x := by rw [← Finset.sum_mul]
      _ ≤ S_fila * M_x := mul_le_mul_of_nonneg_right (h_fila c) hMx_nn
  have h_c_term : ∀ c : Fin 15,
      |(∑ d : Fin 15, y c * A c d * x d)| ≤ S_fila * M_y * M_x := by
    intro c
    calc
      |(∑ d : Fin 15, y c * A c d * x d)|
          ≤ ∑ d : Fin 15, |y c * A c d * x d| := Finset.abs_sum_le_sum_abs _ _
      _ = |y c| * (∑ d : Fin 15, |A c d| * |x d|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [abs_mul, abs_mul]
            ring
      _ ≤ M_y * (S_fila * M_x) :=
            mul_le_mul (hy c) (h_fila_term c)
              (Finset.sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              hMy_nn
      _ = S_fila * M_y * M_x := by ring
  calc
    |(∑ c : Fin 15, ∑ d : Fin 15, y c * A c d * x d)|
        ≤ ∑ c : Fin 15, |(∑ d : Fin 15, y c * A c d * x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin 15, S_fila * M_y * M_x :=
          Finset.sum_le_sum fun c _ => h_c_term c
    _ = 15 * (S_fila * M_y * M_x) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 15 * S_fila * M_y * M_x := by ring
theorem cota_bilineal_quince_ciclos_especifica (A : Fin 15 → Fin 15 → ℝ) (x y : Fin 15 → ℝ)
    (L_max K_max δ_max M_x M_y : ℝ)
    (hL_nn : 0 ≤ L_max)
    (hK_nn : 0 ≤ K_max)
    (hδ_nn : 0 ≤ δ_max)
    (hMx_nn : 0 ≤ M_x)
    (hMy_nn : 0 ≤ M_y)
    (h_fila : ∀ c : Fin 15, (∑ d : Fin 15, |A c d|) ≤ L_max * K_max * δ_max)
    (hx : ∀ d : Fin 15, |x d| ≤ M_x)
    (hy : ∀ c : Fin 15, |y c| ≤ M_y) :
    |(∑ c : Fin 15, ∑ d : Fin 15, y c * A c d * x d)| ≤
      15 * (L_max * K_max * δ_max) * M_y * M_x := by
  have hS_nn : 0 ≤ L_max * K_max * δ_max :=
    mul_nonneg (mul_nonneg hL_nn hK_nn) hδ_nn
  exact cota_bilineal_quince_ciclos A x y (L_max * K_max * δ_max) M_x M_y
    hS_nn hMx_nn hMy_nn h_fila hx hy
#print axioms cota_bilineal_quince_ciclos
#print axioms cota_bilineal_quince_ciclos_especifica
end QCAL.CotaBilinealQuinceCiclos
