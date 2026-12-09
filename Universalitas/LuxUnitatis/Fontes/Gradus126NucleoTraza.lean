import Mathlib
/-! Autor: José Manuel Mota Burruezo. Fuente de conversación con comentarios abreviados y formato normalizado. Candidato sin compilación verificada. -/
noncomputable section
namespace QCAL.NucleoTrazaWeilGuinand
open Real
def nucleoPolar (γ : ℝ) : ℝ :=
  Real.exp (γ / 2) + Real.exp (-γ / 2)
def acoplamientoTrazaPrimo (γ : ℝ) (p r : ℕ) : ℝ :=
  Real.log (p : ℝ) *
    Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) *
    Real.cos (γ * ((r : ℝ) * Real.log (p : ℝ)))
theorem nucleoPolar_par_y_cota_dos (γ : ℝ) :
    nucleoPolar (-γ) = nucleoPolar γ ∧
    (2 : ℝ) ≤ nucleoPolar γ := by
  refine ⟨?_, ?_⟩
  · unfold nucleoPolar
    have h1 : (-γ) / 2 = -(γ / 2) := by ring
    have h2 : -(-γ) / 2 = γ / 2 := by ring
    rw [h1, h2, add_comm]
  · unfold nucleoPolar
    have h_pos1 : 0 < Real.exp (γ / 2) := Real.exp_pos (γ / 2)
    have h_pos2 : 0 < Real.exp (-γ / 2) := Real.exp_pos (-γ / 2)
    have h_prod : Real.exp (γ / 2) * Real.exp (-γ / 2) = 1 := by
      rw [← Real.exp_add]
      have h0 : γ / 2 + -γ / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    have h_sq : 0 ≤ (Real.exp (γ / 2) - Real.exp (-γ / 2)) ^ 2 := sq_nonneg _
    nlinarith
theorem abs_acoplamientoTrazaPrimo_le (γ : ℝ) (p r : ℕ) (hp : 1 ≤ p) :
    |acoplamientoTrazaPrimo γ p r| ≤
      Real.log (p : ℝ) * Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) := by
  unfold acoplamientoTrazaPrimo
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hexp_nn : 0 ≤ Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) := (Real.exp_pos _).le
  have hpeso_nn : 0 ≤ Real.log (p : ℝ) * Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) :=
    mul_nonneg hlog_nn hexp_nn
  rw [abs_mul, abs_of_nonneg hpeso_nn]
  calc
    Real.log (p : ℝ) * Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) *
        |Real.cos (γ * ((r : ℝ) * Real.log (p : ℝ)))|
      ≤ Real.log (p : ℝ) * Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
    _ = Real.log (p : ℝ) * Real.exp (-((r : ℝ) * Real.log (p : ℝ)) / 2) := mul_one _
#print axioms nucleoPolar_par_y_cota_dos
#print axioms abs_acoplamientoTrazaPrimo_le
end QCAL.NucleoTrazaWeilGuinand
