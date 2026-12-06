import Mathlib
open Matrix BigOperators
namespace QCAL_Relatio_Bloques

def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if u < v then some (u, v) else none

def B_inc (n : ℕ) : Matrix (Fin n) (Fin (orderedPairs n).length) ℚ :=
  Matrix.of fun i e =>
    let (u, v) := (orderedPairs n).get e
    if i = u then -1 else if i = v then 1 else 0

def J_mat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun _ _ => 1

-- The arbitrary-n counting proof remains open in the supplied source.
abbrev B7 := B_inc 7
abbrev C6 := B_inc 6

theorem cardinalities_B7_C6 :
    (orderedPairs 7).length = 21 ∧ (orderedPairs 6).length = 15 := by decide

theorem laplacian_K7_exact :
    B7 * B7.transpose = (7 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) - J_mat 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem laplacian_C6_exact :
    C6 * C6.transpose = (6 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) - J_mat 6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem J6_mul_C6_eq_zero : J_mat 6 * C6 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def pairs21 (e : Fin 21) : Fin 7 × Fin 7 :=
  (orderedPairs 7).get (e.cast cardinalities_B7_C6.1.symm)

def pairs15 (p : Fin 15) : Fin 6 × Fin 6 :=
  (orderedPairs 6).get (p.cast cardinalities_B7_C6.2.symm)

def B7_int : Matrix (Fin 7) (Fin 21) ℤ :=
  Matrix.of fun i e =>
    let (u, v) := pairs21 e
    if i = u then -1 else if i = v then 1 else 0

def F_int : Matrix (Fin 21) (Fin 15) ℤ :=
  Matrix.of fun e p =>
    let (u, v) := pairs21 e
    let (a, b) := pairs15 p
    if (u, v) = (0, a.succ) then 1
    else if (u, v) = (a.succ, b.succ) then 1
    else if (u, v) = (0, b.succ) then -1 else 0

theorem B7_mul_F_eq_zero : B7_int * F_int = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def LatticeCycles : AddSubgroup (Fin 21 → ℤ) where
  carrier := {x | B7_int *ᵥ x = 0}
  zero_mem' := by simp [mulVec_zero]
  add_mem' {x y} hx hy := by simp [mulVec_add, hx, hy]
  neg_mem' {x} hx := by simp [mulVec_neg, hx]

def F_lift (z : Fin 15 → ℤ) : Fin 21 → ℤ := F_int *ᵥ z

theorem F_lift_mem_lattice (z : Fin 15 → ℤ) : F_lift z ∈ LatticeCycles := by
  change B7_int *ᵥ (F_int *ᵥ z) = 0
  rw [mulVec_mulVec, B7_mul_F_eq_zero, zero_mulVec]

def proj_periph (x : Fin 21 → ℤ) : Fin 15 → ℤ :=
  fun p => x (⟨p.val + 6, by omega⟩ : Fin 21)

def E : Matrix (Fin 15) (Fin 21) ℤ :=
  Matrix.of fun p e => if e.val = p.val + 6 then 1 else 0

theorem E_mul_F : E * F_int = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem F_lift_injective : Function.Injective F_lift := by
  intro x y h
  have hh := congrArg (fun z => E *ᵥ z) h
  simpa only [F_lift, mulVec_mulVec, E_mul_F, one_mulVec] using hh

theorem lattice_isomorphism_Z15 (x : Fin 21 → ℤ) (hx : x ∈ LatticeCycles) :
    F_lift (proj_periph x) = x := by
  have hh : B7_int *ᵥ x = 0 := hx
  ext e
  fin_cases e <;>
    simp [F_lift, proj_periph, F_int, pairs21, pairs15, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals
    first | rfl
      | (have h := congr_fun hh 1; simp [B7_int, pairs21, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ] at h; linarith)
      | (have h := congr_fun hh 2; simp [B7_int, pairs21, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ] at h; linarith)
      | (have h := congr_fun hh 3; simp [B7_int, pairs21, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ] at h; linarith)
      | (have h := congr_fun hh 4; simp [B7_int, pairs21, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ] at h; linarith)
      | (have h := congr_fun hh 5; simp [B7_int, pairs21, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ] at h; linarith)
      | (have h := congr_fun hh 6; simp [B7_int, pairs21, orderedPairs, mulVec, dotProduct, Fin.sum_univ_succ] at h; linarith)

-- Block 05 general algebraic proofs are retained in
-- archive/Rigiditatis/revision1/RelatioProjector.lean.
#print axioms cardinalities_B7_C6
#print axioms laplacian_K7_exact
#print axioms laplacian_C6_exact
#print axioms J6_mul_C6_eq_zero
#print axioms B7_mul_F_eq_zero
#print axioms F_lift_mem_lattice
#print axioms E_mul_F
#print axioms F_lift_injective
#print axioms lattice_isomorphism_Z15
end QCAL_Relatio_Bloques
