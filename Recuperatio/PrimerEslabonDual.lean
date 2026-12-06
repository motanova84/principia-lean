import Mathlib
import Recuperatio.QuotientIsomorphisms
open Matrix
namespace QCAL_PrimerEslabonDual
open QCAL_Bloques_06_07_08 QCAL_QuotientIsomorphisms

def castZ15ToQ15 : (Fin 15 → ℤ) →+ (Fin 15 → ℚ) where
  toFun n := fun j => (n j : ℚ)
  map_zero' := by ext j; simp
  map_add' n₁ n₂ := by ext j; simp

def dualMapQ15 : (Fin 15 → ℤ) →+ (Fin 15 → ℚ) where
  toFun m := G_inv_rat *ᵥ (castZ15ToQ15 m)
  map_zero' := by simp [map_zero, mulVec_zero]
  map_add' m₁ m₂ := by simp [map_add, mulVec_add]

def DualLatticeQ : AddSubgroup (Fin 15 → ℚ) := dualMapQ15.range

theorem dualMapQ15_injective : Function.Injective dualMapQ15 := by
  intro m₁ m₂ h
  have hh := congrArg (fun w => G_rat *ᵥ w) h
  change G_rat *ᵥ (G_inv_rat *ᵥ castZ15ToQ15 m₁) =
    G_rat *ᵥ (G_inv_rat *ᵥ castZ15ToQ15 m₂) at hh
  simp only [mulVec_mulVec, G_rat_mul_inv, one_mulVec] at hh
  funext j
  exact Int.cast_injective (congr_fun hh j)

def PrimalInDual : AddSubgroup DualLatticeQ where
  carrier := {w | ∃ n : Fin 15 → ℤ, w.1 = castZ15ToQ15 n}
  zero_mem' := ⟨0, by simp [map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨n₁,hn₁⟩ ⟨n₂,hn₂⟩
    exact ⟨n₁+n₂, by simp [hn₁, hn₂, map_add]⟩
  neg_mem' := by
    rintro _ ⟨n,hn⟩
    exact ⟨-n, by simp [hn, map_neg]⟩

def toDualLatticeHom : (Fin 15 → ℤ) →+ DualLatticeQ where
  toFun m := ⟨dualMapQ15 m, ⟨m,rfl⟩⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' m₁ m₂ := by apply Subtype.ext; simp

theorem toDualLatticeHom_surjective : Function.Surjective toDualLatticeHom := by
  rintro ⟨w,m,rfl⟩
  exact ⟨m,rfl⟩

theorem comap_PrimalInDual_eq_RangeG : PrimalInDual.comap toDualLatticeHom = RangeG := by
  ext m
  change (∃ n : Fin 15 → ℤ, dualMapQ15 m = castZ15ToQ15 n) ↔
    ∃ n : Fin 15 → ℤ, m = G_int *ᵥ n
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n, dualMapQ15_injective ?_⟩
    rw [h]
    exact (primal_mem_dual n).symm
  · rintro ⟨n,rfl⟩
    exact ⟨n, primal_mem_dual n⟩

def pi_quot : (Fin 15 → ℤ) →+ (DualLatticeQ ⧸ PrimalInDual) :=
  (QuotientAddGroup.mk' PrimalInDual).comp toDualLatticeHom

theorem pi_quot_surjective : Function.Surjective pi_quot :=
  (QuotientAddGroup.mk'_surjective PrimalInDual).comp toDualLatticeHom_surjective

theorem ker_pi_quot_eq_RangeG : pi_quot.ker = RangeG := by
  rw [pi_quot, AddMonoidHom.ker_comp, QuotientAddGroup.ker_mk']
  exact comap_PrimalInDual_eq_RangeG

noncomputable def dualModPrimal_equiv_Z15ModG :
    (DualLatticeQ ⧸ PrimalInDual) ≃+ ((Fin 15 → ℤ) ⧸ RangeG) :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective pi_quot pi_quot_surjective).symm).trans
    (QuotientAddGroup.quotientEquivOfEq ker_pi_quot_eq_RangeG)

noncomputable def full_discriminant_isomorphism_F7_5 :
    (DualLatticeQ ⧸ PrimalInDual) ≃+ (Fin 5 → ZMod 7) :=
  dualModPrimal_equiv_Z15ModG.trans discriminant_quotient_equiv_F7_5

#print axioms dualMapQ15_injective
#print axioms toDualLatticeHom_surjective
#print axioms comap_PrimalInDual_eq_RangeG
#print axioms pi_quot_surjective
#print axioms ker_pi_quot_eq_RangeG
#print axioms dualModPrimal_equiv_Z15ModG
#print axioms full_discriminant_isomorphism_F7_5
end QCAL_PrimerEslabonDual
