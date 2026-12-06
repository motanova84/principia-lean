import Mathlib

namespace Principia.Relatio.GradusI

def vertexCount : ℕ := 7

def edgeCount : ℕ := Nat.choose vertexCount 2

def triangleCount : ℕ := Nat.choose vertexCount 3

theorem vertexCount_eq_seven : vertexCount = 7 := rfl

theorem edgeCount_eq_twentyOne : edgeCount = 21 := by
  norm_num [edgeCount, vertexCount]

theorem triangleCount_eq_thirtyFive : triangleCount = 35 := by
  norm_num [triangleCount, vertexCount]

end Principia.Relatio.GradusI
