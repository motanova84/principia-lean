import Mathlib
/-! Connexio Heptadelica. Author of project: José Manuel Mota Burruezo.
Algebraic core of a discrete U(1) connection, expressed in an arbitrary group.
Candidate pending compilation; no claim of continuous Cartan torsion or RH. -/
namespace QCAL.ConnexioHeptadelica
variable {G : Type*} [Group G]
def gauge (z : Fin 7 → Fin 7 → G) (g : Fin 7 → G) (i j : Fin 7) : G :=
  (g i)⁻¹ * z i j * g j
def normalizer (z : Fin 7 → Fin 7 → G) (j : Fin 7) : G := (z 0 j)⁻¹
def triangle (z : Fin 7 → Fin 7 → G) (i j : Fin 7) : G :=
  z 0 i * z i j * z j 0
theorem tree_normalization (z : Fin 7 → Fin 7 → G)
    (h : z 0 0 = 1) (j : Fin 7) :
    gauge z (normalizer z) 0 j = 1 := by
  simp [gauge, normalizer, h]
theorem normalized_chord (z : Fin 7 → Fin 7 → G)
    (h : ∀ j, z j 0 = (z 0 j)⁻¹) (i j : Fin 7) :
    gauge z (normalizer z) i j = triangle z i j := by
  simp [gauge, normalizer, triangle, h]
theorem triangle_covariance (z : Fin 7 → Fin 7 → G)
    (g : Fin 7 → G) (i j : Fin 7) :
    triangle (gauge z g) i j = (g 0)⁻¹ * triangle z i j * g 0 := by
  unfold triangle gauge
  group
theorem residual_constant (z : Fin 7 → Fin 7 → G)
    (g : Fin 7 → G) (h : ∀ j, z 0 j = 1)
    (h' : ∀ j, gauge z g 0 j = 1) (j : Fin 7) :
    g j = g 0 := by
  have he : (g 0)⁻¹ * g j = 1 := by simpa [gauge, h] using h' j
  calc
    g j = g 0 * ((g 0)⁻¹ * g j) := by group
    _ = g 0 := by rw [he, mul_one]
theorem triangle_invariance {A : Type*} [CommGroup A]
    (z : Fin 7 → Fin 7 → A) (g : Fin 7 → A) (i j : Fin 7) :
    triangle (gauge z g) i j = triangle z i j := by
  rw [triangle_covariance]
  group
#print axioms tree_normalization
#print axioms normalized_chord
#print axioms triangle_covariance
#print axioms residual_constant
#print axioms triangle_invariance
end QCAL.ConnexioHeptadelica
