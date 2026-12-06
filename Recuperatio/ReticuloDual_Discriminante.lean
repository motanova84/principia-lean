import Mathlib
open Matrix BigOperators
namespace QCAL_Bloques_06_07_08

def pairs15 : Fin 15 → Fin 6 × Fin 6
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (0,4) | 4 => (0,5)
  | 5 => (1,2) | 6 => (1,3) | 7 => (1,4) | 8 => (1,5) | 9 => (2,3)
  | 10 => (2,4) | 11 => (2,5) | 12 => (3,4) | 13 => (3,5) | 14 => (4,5)
def C6_int : Matrix (Fin 6) (Fin 15) ℤ :=
  Matrix.of fun i p => if i = (pairs15 p).1 then 1 else if i = (pairs15 p).2 then -1 else 0
def C6_rat : Matrix (Fin 6) (Fin 15) ℚ := C6_int.map Int.cast
def G_int : Matrix (Fin 15) (Fin 15) ℤ := 1 + C6_int.transpose * C6_int
def G_rat : Matrix (Fin 15) (Fin 15) ℚ := 1 + C6_rat.transpose * C6_rat
def G_inv_rat : Matrix (Fin 15) (Fin 15) ℚ := 1 - (1/7 : ℚ) • (C6_rat.transpose * C6_rat)

set_option maxHeartbeats 0 in
theorem C6_mul_G_eq_seven_C6 : C6_int * G_int = (7 : ℤ) • C6_int := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
theorem G_rat_mul_inv : G_rat * G_inv_rat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
theorem G_inv_mul_rat : G_inv_rat * G_rat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def dualCoord (m : Fin 15 → ℤ) : Fin 15 → ℚ :=
  G_inv_rat *ᵥ (fun j => (m j : ℚ))

theorem cast_G_mulVec (n : Fin 15 → ℤ) :
    (fun j : Fin 15 => ((G_int *ᵥ n) j : ℚ)) = G_rat *ᵥ (fun j => (n j : ℚ)) := by
  ext j
  simp [G_rat, G_int, C6_rat, mulVec, dotProduct]

theorem primal_mem_dual (n : Fin 15 → ℤ) :
    dualCoord (G_int *ᵥ n) = fun j => (n j : ℚ) := by
  unfold dualCoord
  rw [cast_G_mulVec, mulVec_mulVec, G_inv_mul_rat, one_mulVec]

theorem dual_pairing_is_integer (n m : Fin 15 → ℤ) :
    dotProduct (fun j => (n j : ℚ)) (G_rat *ᵥ dualCoord m) = ((dotProduct n m : ℤ) : ℚ) := by
  unfold dualCoord
  rw [mulVec_mulVec, G_rat_mul_inv, one_mulVec]
  simp [dotProduct]

abbrev Vec6_F7 := Fin 6 → ZMod 7
def in_U (x : Vec6_F7) : Prop := ∑ j : Fin 6, x j = 0
instance : DecidablePred in_U := fun x => inferInstanceAs (Decidable (∑ j : Fin 6, x j = 0))
def phi_disc (m : Fin 15 → ℤ) : Vec6_F7 := fun i => ((C6_int *ᵥ m) i : ZMod 7)

theorem phi_disc_mem_U (m : Fin 15 → ℤ) : in_U (phi_disc m) := by
  unfold in_U phi_disc
  have h_sum : ∑ i : Fin 6, (C6_int *ᵥ m) i = 0 := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    rw [← Finset.sum_mul]
    have h_col : ∑ i : Fin 6, C6_int i p = 0 := by fin_cases p <;> decide
    rw [h_col, zero_mul]
  exact_mod_cast h_sum

theorem phi_disc_vanishes_on_primal (n : Fin 15 → ℤ) : phi_disc (G_int *ᵥ n) = 0 := by
  ext i
  unfold phi_disc
  rw [mulVec_mulVec, C6_mul_G_eq_seven_C6]
  simp [smul_mulVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

def starLift (y : Fin 5 → ZMod 7) : Fin 15 → ℤ :=
  fun p => if h : p.val < 5 then (y ⟨p.val,h⟩).val else 0

theorem phi_disc_surjective_onto_U (x : Vec6_F7) (hx : in_U x) :
    ∃ m : Fin 15 → ℤ, phi_disc m = x := by
  refine ⟨starLift (fun k => -x k.succ), ?_⟩
  ext i
  fin_cases i <;>
    simp [phi_disc, starLift, C6_int, pairs15, mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals
    unfold in_U at hx
    simp [Fin.sum_univ_succ] at hx
    linear_combination hx

abbrev QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
def discFormRat (x y : Vec6_F7) : ℚ :=
  - ((∑ j : Fin 6, ((x j).val : ℤ) * ((y j).val : ℤ) : ℤ) : ℚ) / 7
def discForm (x y : Vec6_F7) : QModZ := QuotientAddGroup.mk (discFormRat x y)

theorem discForm_symm (x y : Vec6_F7) : discForm x y = discForm y x := by
  unfold discForm discFormRat
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms C6_mul_G_eq_seven_C6
#print axioms G_rat_mul_inv
#print axioms G_inv_mul_rat
#print axioms cast_G_mulVec
#print axioms primal_mem_dual
#print axioms dual_pairing_is_integer
#print axioms phi_disc_mem_U
#print axioms phi_disc_vanishes_on_primal
#print axioms phi_disc_surjective_onto_U
#print axioms discForm_symm
end QCAL_Bloques_06_07_08
