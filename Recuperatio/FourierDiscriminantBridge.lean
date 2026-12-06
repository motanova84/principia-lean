import Mathlib
open BigOperators
namespace QCAL.FourierDiscriminantBridge
def embed (a : Fin 5 → ZMod 7) : Fin 6 → ZMod 7 :=
  Fin.cons (- ∑ j : Fin 5, a j) a
def bilinear (a b : Fin 5 → ZMod 7) : ZMod 7 :=
  (∑ j : Fin 5, a j * b j) + (∑ j : Fin 5, a j) * (∑ j : Fin 5, b j)
theorem embed_sum_zero (a : Fin 5 → ZMod 7) : ∑ j : Fin 6, embed a j = 0 := by
  simp [embed, Fin.sum_univ_succ]
theorem dot_transport (a b : Fin 5 → ZMod 7) :
    ∑ j : Fin 6, embed a j * embed b j = bilinear a b := by
  simp [embed, bilinear, Fin.sum_univ_succ] <;> ring
#print axioms embed_sum_zero
#print axioms dot_transport
end QCAL.FourierDiscriminantBridge
