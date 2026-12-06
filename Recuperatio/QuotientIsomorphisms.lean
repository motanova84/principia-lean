import Mathlib
import Recuperatio.ClausuraDiscriminantis
open Matrix BigOperators
namespace QCAL_QuotientIsomorphisms
open QCAL_Bloques_06_07_08

def SubU : AddSubgroup Vec6_F7 where
  carrier := {x | in_U x}
  zero_mem' := by simp [in_U]
  add_mem' {x y} hx hy := by
    change in_U (x+y)
    unfold in_U at *
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change in_U (-x)
    unfold in_U at *
    rw [Finset.sum_neg_distrib, hx, neg_zero]

def phi_hom : (Fin 15 → ℤ) →+ SubU where
  toFun m := ⟨phi_disc m, phi_disc_mem_U m⟩
  map_zero' := by ext i; simp [phi_disc, mulVec_zero]
  map_add' m₁ m₂ := by ext i; simp [phi_disc, mulVec_add, Int.cast_add]

def RangeG : AddSubgroup (Fin 15 → ℤ) where
  carrier := {m | ∃ n : Fin 15 → ℤ, m = G_int *ᵥ n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁,rfl⟩ ⟨n₂,rfl⟩
    exact ⟨n₁+n₂, by simp [mulVec_add]⟩
  neg_mem' := by
    rintro _ ⟨n,rfl⟩
    exact ⟨-n, by simp [mulVec_neg]⟩

theorem ker_phi_hom_eq_RangeG : phi_hom.ker = RangeG := by
  ext m
  change phi_hom m = 0 ↔ ∃ n : Fin 15 → ℤ, m = G_int *ᵥ n
  rw [← ker_phi_eq_range_G]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem phi_hom_surjective : Function.Surjective phi_hom := by
  rintro ⟨x,hx⟩
  obtain ⟨m,hm⟩ := phi_disc_surjective_onto_U x hx
  exact ⟨m, Subtype.ext hm⟩

noncomputable def quotient_Z15_mod_G_equiv_U :
    ((Fin 15 → ℤ) ⧸ RangeG) ≃+ SubU :=
  (QuotientAddGroup.quotientEquivOfEq ker_phi_hom_eq_RangeG.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective phi_hom phi_hom_surjective)

def U_equiv_F7_5 : SubU ≃+ (Fin 5 → ZMod 7) where
  toFun x := fun i => x.1 i.succ
  invFun y := ⟨Fin.cons (- ∑ i : Fin 5, y i) y, by
    change in_U _
    unfold in_U
    simp [Fin.sum_univ_succ]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    fin_cases j
    · have hx : ∑ k : Fin 6, x.1 k = 0 := x.2
      simp [Fin.sum_univ_succ] at hx ⊢
      linear_combination hx
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv y := by funext i; rfl
  map_add' x₁ x₂ := by funext i; rfl

noncomputable def discriminant_quotient_equiv_F7_5 :
    ((Fin 15 → ℤ) ⧸ RangeG) ≃+ (Fin 5 → ZMod 7) :=
  quotient_Z15_mod_G_equiv_U.trans U_equiv_F7_5

#print axioms ker_phi_hom_eq_RangeG
#print axioms phi_hom_surjective
#print axioms quotient_Z15_mod_G_equiv_U
#print axioms U_equiv_F7_5
#print axioms discriminant_quotient_equiv_F7_5
end QCAL_QuotientIsomorphisms
