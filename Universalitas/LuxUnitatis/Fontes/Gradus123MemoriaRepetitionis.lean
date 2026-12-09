import Mathlib
/-! Autor: José Manuel Mota Burruezo. Variante propuesta en conversación, comentarios abreviados. No compilada. -/
noncomputable section
namespace QCAL.MemoriaRepetitionis
def longitud (p : ℕ) : ℝ := Real.log (p : ℝ)
def recorrido (p r : ℕ) : ℝ := (r : ℝ) * longitud p
def amplitud (p r : ℕ) : ℝ := Real.exp (-recorrido p r / 2)
def paso (s : ℂ) (p : ℕ) : ℂ := Complex.exp (-s * (longitud p : ℂ))
theorem cancelacion_repeticion (p r : ℕ) (hr : 0 < r) :
    (1 / (r : ℝ)) * recorrido p r = longitud p := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold recorrido
  field_simp [hr0]
theorem peso_primitivo (p r : ℕ) (hr : 0 < r) :
    (1 / (r : ℝ)) * recorrido p r * amplitud p r =
      longitud p * amplitud p r := by
  rw [cancelacion_repeticion p r hr]
theorem longitud_positiva (p : ℕ) (hp : 2 ≤ p) : 0 < longitud p := by
  unfold longitud
  apply Real.log_pos
  exact_mod_cast (show 1 < p by omega)
theorem amplitud_elemental_contrae (p : ℕ) (hp : 2 ≤ p) :
    0 < amplitud p 1 ∧ amplitud p 1 < 1 := by
  have hl := longitud_positiva p hp
  unfold amplitud recorrido
  simp only [Nat.cast_one, one_mul]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
theorem derivada_paso (s : ℂ) (p : ℕ) :
    HasDerivAt (fun z : ℂ => paso z p) (-(longitud p : ℂ) * paso s p) s := by
  unfold paso
  have h := ((hasDerivAt_id s).neg.mul_const (longitud p : ℂ)).cexp
  convert h using 1 <;> ring
theorem signo_resolvente (z ell : ℂ) (hz : z ≠ 1) :
    -(-(ell * z) / (1 - z)) = ell * z / (1 - z) := by ring
#print axioms cancelacion_repeticion
#print axioms peso_primitivo
#print axioms longitud_positiva
#print axioms amplitud_elemental_contrae
#print axioms derivada_paso
#print axioms signo_resolvente
end QCAL.MemoriaRepetitionis
