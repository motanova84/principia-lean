import Mathlib
open Matrix BigOperators
namespace QCAL_HodgePiCodeBridge

/-! Recovered PGCR v2 candidate. Graph flow closure is not logical consistency.
No blockchain action or physical measurement is asserted. -/

def orderedPairs7 : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun u =>
    (List.finRange 7).filterMap fun v =>
      if u < v then some (u,v) else none

theorem card_pairs7 : orderedPairs7.length = 21 := by decide

def pairs21 (e : Fin 21) : Fin 7 × Fin 7 :=
  orderedPairs7.get (e.cast card_pairs7.symm)

def B7 : Matrix (Fin 7) (Fin 21) ℚ :=
  Matrix.of fun i e =>
    let (u,v) := pairs21 e
    if i = u then -1 else if i = v then 1 else 0

def J7 : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun _ _ => 1

set_option maxHeartbeats 0 in
theorem B7_mul_B7t :
    B7 * B7.transpose = (7 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) - J7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
theorem Bt7_mul_J7 : B7.transpose * J7 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
theorem J7_mul_B7 : J7 * B7 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def Pi_gauge : Matrix (Fin 21) (Fin 21) ℚ := (1/7 : ℚ) • (B7.transpose * B7)
def Pi_cycle : Matrix (Fin 21) (Fin 21) ℚ := 1 - Pi_gauge

theorem Pi_gauge_idempotent : Pi_gauge * Pi_gauge = Pi_gauge := by
  have h_sq : (B7.transpose * B7) * (B7.transpose * B7) =
      (7 : ℚ) • (B7.transpose * B7) := by
    calc
      _ = B7.transpose * ((B7 * B7.transpose) * B7) := by simp only [Matrix.mul_assoc]
      _ = B7.transpose * (((7 : ℚ) • 1 - J7) * B7) := by rw [B7_mul_B7t]
      _ = _ := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, J7_mul_B7, sub_zero, Matrix.mul_smul]
  unfold Pi_gauge
  rw [Matrix.smul_mul, Matrix.mul_smul, h_sq, smul_smul, smul_smul]
  norm_num

theorem Pi_gauge_symmetric : Pi_gauge.transpose = Pi_gauge := by
  simp [Pi_gauge, Matrix.transpose_mul]

theorem Pi_cycle_symmetric : Pi_cycle.transpose = Pi_cycle := by
  simp [Pi_cycle, Pi_gauge_symmetric]

theorem hodge_orthogonal_decomposition :
    Pi_cycle * Pi_cycle = Pi_cycle ∧ Pi_gauge * Pi_cycle = 0 ∧ Pi_cycle * Pi_gauge = 0 := by
  have hG := Pi_gauge_idempotent
  refine ⟨?_, ?_, ?_⟩
  · unfold Pi_cycle
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hG]
    abel
  · unfold Pi_cycle
    rw [Matrix.mul_sub, Matrix.mul_one, hG, sub_self]
  · unfold Pi_cycle
    rw [Matrix.sub_mul, Matrix.one_mul, hG, sub_self]

theorem B7_mul_Pi_gauge : B7 * Pi_gauge = B7 := by
  unfold Pi_gauge
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, B7_mul_B7t,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, J7_mul_B7, sub_zero, smul_smul]
  norm_num

theorem cycle_component_in_ker_B7 (w : Fin 21 → ℚ) :
    B7 *ᵥ (Pi_cycle *ᵥ w) = 0 := by
  rw [mulVec_mulVec]
  have hB : B7 * Pi_cycle = 0 := by
    unfold Pi_cycle
    rw [Matrix.mul_sub, Matrix.mul_one, B7_mul_Pi_gauge, sub_self]
  rw [hB, zero_mulVec]

theorem gauge_zero_iff_boundary_zero (w : Fin 21 → ℚ) :
    Pi_gauge *ᵥ w = 0 ↔ B7 *ᵥ w = 0 := by
  constructor
  · intro h
    have hh := congrArg (fun z => B7 *ᵥ z) h
    simpa only [mulVec_mulVec, B7_mul_Pi_gauge, mulVec_zero] using hh
  · intro h
    unfold Pi_gauge
    rw [smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero]

abbrev SectorF7_5 := Fin 5 → ZMod 7
abbrev HyperplaneVec6 := Fin 6 → ZMod 7

def embedSectorInU (y : SectorF7_5) : HyperplaneVec6 :=
  Fin.cons (- ∑ i : Fin 5, y i) y

theorem piCode_sector_conservation (y : SectorF7_5) :
    ∑ j : Fin 6, embedSectorInU y j = 0 := by
  simp [embedSectorInU, Fin.sum_univ_succ]

def psiGlobalQCAL (w : Fin 21 → ℚ) (N_ok N_tot : ℚ) : ℚ :=
  let g := Pi_gauge *ᵥ w
  (1 / (1 + dotProduct g g)) * (N_ok / N_tot)

theorem global_coherence_unit_iff (w : Fin 21 → ℚ) (N_ok N_tot : ℚ)
    (h_tot : 0 < N_tot) (h_ok_nonneg : 0 ≤ N_ok) (h_ok_le : N_ok ≤ N_tot) :
    psiGlobalQCAL w N_ok N_tot = 1 ↔ (Pi_gauge *ᵥ w = 0 ∧ N_ok = N_tot) := by
  unfold psiGlobalQCAL
  set g := Pi_gauge *ᵥ w
  have hn : 0 ≤ dotProduct g g := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun e _ => mul_self_nonneg (g e)
  have hd : 0 < 1 + dotProduct g g := by linarith
  constructor
  · intro h
    have hh : N_ok = (1 + dotProduct g g) * N_tot := by
      field_simp [ne_of_gt hd, ne_of_gt h_tot] at h
      nlinarith
    have hp := mul_nonneg hn (le_of_lt h_tot)
    have hz : dotProduct g g * N_tot = 0 := by nlinarith
    have hg : dotProduct g g = 0 := (mul_eq_zero.mp hz).resolve_right (ne_of_gt h_tot)
    have hv : g = 0 := by
      simp only [dotProduct] at hg
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_self_nonneg (g e))] at hg
      funext e
      exact mul_self_eq_zero.mp (hg e (Finset.mem_univ e))
    exact ⟨hv, by rw [hg] at hh; simpa using hh⟩
  · rintro ⟨hv,rfl⟩
    rw [hv, dotProduct_zero, div_self (ne_of_gt h_tot)]
    norm_num

#print axioms B7_mul_B7t
#print axioms Bt7_mul_J7
#print axioms J7_mul_B7
#print axioms Pi_gauge_idempotent
#print axioms Pi_gauge_symmetric
#print axioms Pi_cycle_symmetric
#print axioms hodge_orthogonal_decomposition
#print axioms B7_mul_Pi_gauge
#print axioms cycle_component_in_ker_B7
#print axioms gauge_zero_iff_boundary_zero
#print axioms piCode_sector_conservation
#print axioms global_coherence_unit_iff
end QCAL_HodgePiCodeBridge
