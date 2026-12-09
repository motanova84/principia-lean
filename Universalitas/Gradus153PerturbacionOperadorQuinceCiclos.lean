import Mathlib
/-! GRADUS II.153 — Autor: José Manuel Mota Burruezo.
Cuerpos de prueba aportados, comentarios abreviados. Compilación pendiente.
Cotas de entrada y fila; no formaliza aún norma espectral ni incidencia concreta. -/
noncomputable section
namespace QCAL.PerturbacionOperadorQuinceCiclos
open BigOperators
def deltaOp15 (B : Fin 15 → Fin 21 → ℝ) (Δw : Fin 21 → ℝ) (c d : Fin 15) : ℝ :=
  ∑ e : Fin 21, B c e * Δw e * B d e
theorem deltaOp15_entrada_le (B : Fin 15 → Fin 21 → ℝ) (Δw : Fin 21 → ℝ)
    (δ_max : ℝ) (hδ : 0 ≤ δ_max)
    (h_edge : ∀ e : Fin 21, |Δw e| ≤ δ_max)
    (c d : Fin 15) :
    |deltaOp15 B Δw c d| ≤ δ_max * ∑ e : Fin 21, |B c e| * |B d e| := by
  unfold deltaOp15
  calc
    |∑ e : Fin 21, B c e * Δw e * B d e|
        ≤ ∑ e : Fin 21, |B c e * Δw e * B d e| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e : Fin 21, |Δw e| * (|B c e| * |B d e|) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [abs_mul, abs_mul]
          ring
    _ ≤ ∑ e : Fin 21, δ_max * (|B c e| * |B d e|) := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact mul_le_mul_of_nonneg_right (h_edge e)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = δ_max * ∑ e : Fin 21, |B c e| * |B d e| := by
          rw [← Finset.mul_sum]
theorem deltaOp15_fila_le_comparticion (B : Fin 15 → Fin 21 → ℝ) (Δw : Fin 21 → ℝ)
    (δ_max : ℝ) (hδ : 0 ≤ δ_max)
    (h_edge : ∀ e : Fin 21, |Δw e| ≤ δ_max)
    (c : Fin 15) :
    (∑ d : Fin 15, |deltaOp15 B Δw c d|) ≤
      δ_max * ∑ e : Fin 21, |B c e| * (∑ d : Fin 15, |B d e|) := by
  calc
    (∑ d : Fin 15, |deltaOp15 B Δw c d|)
        ≤ ∑ d : Fin 15, δ_max * (∑ e : Fin 21, |B c e| * |B d e|) :=
          Finset.sum_le_sum fun d _ => deltaOp15_entrada_le B Δw δ_max hδ h_edge c d
    _ = δ_max * ∑ d : Fin 15, ∑ e : Fin 21, |B c e| * |B d e| := by
          rw [← Finset.mul_sum]
    _ = δ_max * ∑ e : Fin 21, ∑ d : Fin 15, |B c e| * |B d e| := by
          rw [Finset.sum_comm]
    _ = δ_max * ∑ e : Fin 21, |B c e| * (∑ d : Fin 15, |B d e|) := by
          congr 1
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum]
theorem deltaOp15_fila_le_longitud_comparticion (B : Fin 15 → Fin 21 → ℝ) (Δw : Fin 21 → ℝ)
    (δ_max L_max K_max : ℝ)
    (hδ : 0 ≤ δ_max)
    (hK : 0 ≤ K_max)
    (h_edge : ∀ e : Fin 21, |Δw e| ≤ δ_max)
    (c : Fin 15)
    (h_len : (∑ e : Fin 21, |B c e|) ≤ L_max)
    (h_share : ∀ e : Fin 21, (∑ d : Fin 15, |B d e|) ≤ K_max) :
    (∑ d : Fin 15, |deltaOp15 B Δw c d|) ≤ L_max * K_max * δ_max := by
  have h_inner :
      (∑ e : Fin 21, |B c e| * (∑ d : Fin 15, |B d e|)) ≤ L_max * K_max := by
    calc
      (∑ e : Fin 21, |B c e| * (∑ d : Fin 15, |B d e|))
          ≤ ∑ e : Fin 21, |B c e| * K_max := by
            refine Finset.sum_le_sum fun e _ => ?_
            exact mul_le_mul_of_nonneg_left (h_share e) (abs_nonneg _)
      _ = (∑ e : Fin 21, |B c e|) * K_max := by
            rw [← Finset.sum_mul]
      _ ≤ L_max * K_max :=
            mul_le_mul_of_nonneg_right h_len hK
  calc
    (∑ d : Fin 15, |deltaOp15 B Δw c d|)
        ≤ δ_max * ∑ e : Fin 21, |B c e| * (∑ d : Fin 15, |B d e|) :=
          deltaOp15_fila_le_comparticion B Δw δ_max hδ h_edge c
    _ ≤ δ_max * (L_max * K_max) :=
          mul_le_mul_of_nonneg_left h_inner hδ
    _ = L_max * K_max * δ_max := by ring
#print axioms deltaOp15_entrada_le
#print axioms deltaOp15_fila_le_comparticion
#print axioms deltaOp15_fila_le_longitud_comparticion
end QCAL.PerturbacionOperadorQuinceCiclos
