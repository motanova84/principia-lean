import Mathlib

namespace Principia.GradusI

abbrev Vertex (n : ℕ) := Fin n

def edges (n : ℕ) : Finset (Finset (Vertex n)) :=
  (Finset.univ : Finset (Vertex n)).powersetCard 2

theorem edge_iff (n : ℕ) (s : Finset (Vertex n)) :
    s ∈ edges n ↔ s.card = 2 := by
  simp [edges, Finset.mem_powersetCard]

theorem theorema_I_001 (n : ℕ) :
    (edges n).card = n.choose 2 := by
  simp [edges, Finset.card_powersetCard]

theorem theorema_I_001_formula (n : ℕ) :
    (edges n).card = n * (n - 1) / 2 := by
  rw [theorema_I_001]
  exact Nat.choose_two_right n

theorem k7_edges : (edges 7).card = 21 := by
  rw [theorema_I_001]
  decide

def graphChoices (n : ℕ) := (edges n).powerset

theorem graphChoices_card (n : ℕ) :
    (graphChoices n).card = 2 ^ (n.choose 2) := by
  rw [graphChoices, Finset.card_powerset, theorema_I_001]

#print axioms edge_iff
#print axioms theorema_I_001
#print axioms theorema_I_001_formula
#print axioms k7_edges
#print axioms graphChoices_card

end Principia.GradusI
