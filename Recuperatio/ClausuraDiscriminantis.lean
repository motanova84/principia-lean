import Mathlib
import Recuperatio.ReticuloDual_Discriminante
open Matrix BigOperators
namespace QCAL_Bloques_06_07_08

theorem ker_phi_eq_range_G (m : Fin 15 → ℤ) :
    phi_disc m = 0 ↔ ∃ n : Fin 15 → ℤ, m = G_int *ᵥ n := by
  constructor
  · intro h_ker
    let q : Fin 6 → ℤ := fun i => (C6_int *ᵥ m) i / 7
    have h_div : C6_int *ᵥ m = (7 : ℤ) • q := by
      ext i
      have h_mod : ((C6_int *ᵥ m) i : ZMod 7) = 0 := congr_fun h_ker i
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h_mod
      simp only [q, Pi.smul_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' h_mod).symm
    refine ⟨m - C6_int.transpose *ᵥ q, ?_⟩
    have h_GCt : G_int * C6_int.transpose = (7 : ℤ) • C6_int.transpose := by
      have h_symm_G : G_int.transpose = G_int := by
        simp [G_int, Matrix.transpose_add, Matrix.transpose_mul]
      calc
        _ = (C6_int * G_int).transpose := by rw [Matrix.transpose_mul, h_symm_G]
        _ = ((7 : ℤ) • C6_int).transpose := by rw [C6_mul_G_eq_seven_C6]
        _ = _ := by simp
    calc m
        = m + C6_int.transpose *ᵥ ((7 : ℤ) • q) - (7 : ℤ) • (C6_int.transpose *ᵥ q) := by
            rw [mulVec_smul]; abel
      _ = m + C6_int.transpose *ᵥ (C6_int *ᵥ m) - (G_int * C6_int.transpose) *ᵥ q := by
            rw [h_div, h_GCt, smul_mulVec]
      _ = (1 + C6_int.transpose * C6_int) *ᵥ m - G_int *ᵥ (C6_int.transpose *ᵥ q) := by
            rw [add_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]
      _ = G_int *ᵥ (m - C6_int.transpose *ᵥ q) := by
            simp only [G_int, mulVec_sub]
  · rintro ⟨n, rfl⟩
    exact phi_disc_vanishes_on_primal n

lemma neg_div_seven_eq_zero_in_QModZ {k : ℤ}
    (h : QuotientAddGroup.mk (- (k : ℚ) / 7) = (0 : QModZ)) :
    (k : ZMod 7) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨m, hm⟩
  simp only [zsmul_eq_mul] at hm
  have hk : k = 7 * (-m) := by
    have hq : (- (k : ℚ)) = 7 * ((m : ℚ)) := by linarith
    have hk_rat : (k : ℚ) = ((7 * (-m) : ℤ) : ℚ) := by push_cast; linarith
    exact Int.cast_injective hk_rat
  rw [hk, Int.cast_mul, Int.cast_ofNat]
  change (7 : ZMod 7) * _ = 0
  norm_num

theorem dot_nondegenerate_U (x : Vec6_F7) (hx : in_U x)
    (h : ∀ y : Vec6_F7, in_U y → dotProduct x y = 0) : x = 0 := by
  have hc : ∀ i : Fin 6, x i = x 0 := by
    intro i
    fin_cases i
    · rfl
    · have hh := h ![1,-1,0,0,0,0] (by decide)
      simp [dotProduct, Fin.sum_univ_succ] at hh
      linear_combination -hh
    · have hh := h ![1,0,-1,0,0,0] (by decide)
      simp [dotProduct, Fin.sum_univ_succ] at hh
      linear_combination -hh
    · have hh := h ![1,0,0,-1,0,0] (by decide)
      simp [dotProduct, Fin.sum_univ_succ] at hh
      linear_combination -hh
    · have hh := h ![1,0,0,0,-1,0] (by decide)
      simp [dotProduct, Fin.sum_univ_succ] at hh
      linear_combination -hh
    · have hh := h ![1,0,0,0,0,-1] (by decide)
      simp [dotProduct, Fin.sum_univ_succ] at hh
      linear_combination -hh
  have hz : (6 : ZMod 7) * x 0 = 0 := by
    unfold in_U at hx
    simp [Fin.sum_univ_succ, hc 1, hc 2, hc 3, hc 4, hc 5] at hx
    linear_combination hx
  have h0 := (mul_eq_zero.mp hz).resolve_left (by decide)
  funext i
  exact (hc i).trans h0

theorem discForm_nondegenerate (x : Vec6_F7) (hx : in_U x)
    (h_orth : ∀ y : Vec6_F7, in_U y → discForm x y = 0) : x = 0 := by
  apply dot_nondegenerate_U x hx
  intro y hy
  have hb := h_orth y hy
  change QuotientAddGroup.mk
    (- ((∑ j : Fin 6, ((x j).val : ℤ) * ((y j).val : ℤ) : ℤ) : ℚ) / 7) = (0 : QModZ) at hb
  have hh := neg_div_seven_eq_zero_in_QModZ hb
  simpa [dotProduct, Int.cast_sum, Int.cast_mul] using hh

#print axioms ker_phi_eq_range_G
#print axioms neg_div_seven_eq_zero_in_QModZ
#print axioms dot_nondegenerate_U
#print axioms discForm_nondegenerate
end QCAL_Bloques_06_07_08
