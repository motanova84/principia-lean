import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.ResolventeEulerLux
open Real Topology Filter
def pasoPrimo (s : ℂ) (p : ℕ) : ℂ :=
  Complex.exp (-s * (Real.log (p : ℝ) : ℂ))
theorem norm_pasoPrimo_lt_one (s : ℂ) (p : ℕ) (hp : 2 ≤ p) (hs : 0 < s.re) :
    ‖pasoPrimo s p‖ = Real.exp (-s.re * Real.log (p : ℝ)) ∧
    ‖pasoPrimo s p‖ < 1 := by
  unfold pasoPrimo
  have h_re : (-s * (Real.log (p : ℝ) : ℂ)).re = -s.re * Real.log (p : ℝ) := by simp
  have h_norm : ‖Complex.exp (-s * (Real.log (p : ℝ) : ℂ))‖ =
      Real.exp (-s.re * Real.log (p : ℝ)) := by rw [Complex.norm_exp, h_re]
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt_one
  have h_neg : -s.re * Real.log (p : ℝ) < 0 := by nlinarith
  refine ⟨h_norm, ?_⟩
  rw [h_norm]
  exact Real.exp_lt_one_iff.mpr h_neg
theorem resolvente_local_euler_desde_repeticiones (s : ℂ) (p : ℕ)
    (hp : 2 ≤ p) (hs : 0 < s.re) :
    Summable (fun r : ℕ => (pasoPrimo s p) ^ r) ∧
    (∑' r : ℕ, (pasoPrimo s p) ^ r) = (1 - pasoPrimo s p)⁻¹ := by
  have h_lt : ‖pasoPrimo s p‖ < 1 := (norm_pasoPrimo_lt_one s p hp hs).2
  exact ⟨summable_geometric_of_norm_lt_one h_lt, tsum_geometric_of_norm_lt_one h_lt⟩
theorem resolvente_local_linea_critica (γ : ℝ) (p : ℕ) (hp : 2 ≤ p) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
    ‖pasoPrimo s p‖ = Real.exp (-(Real.log (p : ℝ)) / 2) ∧
    (∑' r : ℕ, (pasoPrimo s p) ^ r) = (1 - pasoPrimo s p)⁻¹ := by
  intro s
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have h1 := norm_pasoPrimo_lt_one s p hp hs_pos
  have h2 := resolvente_local_euler_desde_repeticiones s p hp hs_pos
  refine ⟨?_, h2.2⟩
  rw [h1.1, hs_re]
  ring_nf
#print axioms norm_pasoPrimo_lt_one
#print axioms resolvente_local_euler_desde_repeticiones
#print axioms resolvente_local_linea_critica
end QCAL.ResolventeEulerLux
