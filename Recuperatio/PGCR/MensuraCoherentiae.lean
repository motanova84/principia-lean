import Mathlib
open Matrix BigOperators
namespace QCAL_MensuraCoherentiae

/-! PGCR-QCAL v1.0, recovered and adapted from JMMB.
The rational functional is distinct from the proposed exponential functional.
The audit counts are inputs, not inferred from absence of textual sorry.
Candidate pending kernel verification. -/

def orderedPairs6 : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun u =>
    (List.finRange 6).filterMap fun v =>
      if u < v then some (u, v) else none

theorem card_pairs6 : orderedPairs6.length = 15 := by decide

def pairs15 (p : Fin 15) : Fin 6 × Fin 6 :=
  orderedPairs6.get (p.cast card_pairs6.symm)

def C6 : Matrix (Fin 6) (Fin 15) ℚ :=
  Matrix.of fun i p =>
    let (u, v) := pairs15 p
    if i = u then 1 else if i = v then -1 else 0

def G_metric : Matrix (Fin 15) (Fin 15) ℚ :=
  1 + C6.transpose * C6

def relNormSq (v : Fin 15 → ℚ) : ℚ :=
  dotProduct v (G_metric *ᵥ v)

/-- Independent energy expression, manifestly nonnegative. -/
def energy (v : Fin 15 → ℚ) : ℚ :=
  (∑ p : Fin 15, (v p)^2) + (∑ i : Fin 6, ((C6 *ᵥ v) i)^2)

theorem relNormSq_decomp (v : Fin 15 → ℚ) :
    relNormSq v = energy v := by
  unfold relNormSq G_metric energy
  rw [add_mulVec, one_mulVec, dotProduct_add]
  congr 1
  · simp [dotProduct, sq]
  · rw [← mulVec_mulVec]
    simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    ring

theorem energy_nonneg (v : Fin 15 → ℚ) : 0 ≤ energy v := by
  unfold energy
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_eq_zero_iff (v : Fin 15 → ℚ) : energy v = 0 ↔ v = 0 := by
  unfold energy
  constructor
  · intro h
    have h1 : 0 ≤ ∑ p : Fin 15, (v p)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin 6, ((C6 *ᵥ v) i)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs : ∑ p : Fin 15, (v p)^2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (v p))] at hs
    funext p
    have hp := hs p (Finset.mem_univ p)
    exact sq_eq_zero_iff.mp hp
  · rintro rfl
    simp

theorem relNormSq_eq_zero_iff (v : Fin 15 → ℚ) :
    relNormSq v = 0 ↔ v = 0 := by
  rw [relNormSq_decomp, energy_eq_zero_iff]

def psiGeomRat (v : Fin 15 → ℚ) (N_ok N_tot : ℚ) : ℚ :=
  (1 / (1 + relNormSq v)) * (N_ok / N_tot)

theorem coherence_eq_one_iff (v : Fin 15 → ℚ) (N_ok N_tot : ℚ)
    (h_tot : 0 < N_tot) (h_ok_nonneg : 0 ≤ N_ok) (h_ok_le : N_ok ≤ N_tot) :
    psiGeomRat v N_ok N_tot = 1 ↔ (v = 0 ∧ N_ok = N_tot) := by
  have hn : 0 ≤ relNormSq v := by
    rw [relNormSq_decomp]
    exact energy_nonneg v
  have hd : 0 < 1 + relNormSq v := by linarith
  constructor
  · intro h
    unfold psiGeomRat at h
    have hh : N_ok = (1 + relNormSq v) * N_tot := by
      field_simp [ne_of_gt hd, ne_of_gt h_tot] at h
      nlinarith
    have hp : 0 ≤ relNormSq v * N_tot := mul_nonneg hn (le_of_lt h_tot)
    have hz : relNormSq v * N_tot = 0 := by nlinarith
    have hv : relNormSq v = 0 :=
      (mul_eq_zero.mp hz).resolve_right (ne_of_gt h_tot)
    exact ⟨(relNormSq_eq_zero_iff v).mp hv, by rw [hv] at hh; simpa using hh⟩
  · rintro ⟨rfl, rfl⟩
    unfold psiGeomRat
    rw [(relNormSq_eq_zero_iff 0).mpr rfl, div_self (ne_of_gt h_tot)]
    norm_num

def f0Hz : ℚ := 1417001 / 10000
def targetPsi : ℚ := 999999 / 1000000

#print axioms card_pairs6
#print axioms relNormSq_decomp
#print axioms energy_nonneg
#print axioms energy_eq_zero_iff
#print axioms relNormSq_eq_zero_iff
#print axioms coherence_eq_one_iff
end QCAL_MensuraCoherentiae
