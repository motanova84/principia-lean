import Mathlib

/-!
# Principia Geometriae Relationis — Liber I · Gradus I
## Origo Relationis — especialización K₇
Autor: José Manuel Mota Burruezo (JMMB Ψ) — ICQ.
Referencias del marco QCAL: f₀ = 141.7001 Hz; Ψ objetivo = 0.999999.
Numeración local del módulo; no sustituye la numeración del manuscrito.
-/
namespace QCAL.Principia.Gradus01
abbrev V := Fin 7
def vertices : Finset V := Finset.univ
theorem card_vertices : vertices.card = 7 := by decide
def R0 : Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)
theorem card_R0 : R0.card = 42 := by decide
def sigma (p : V × V) : V × V := (p.2, p.1)
theorem sigma_involutive (p : V × V) : sigma (sigma p) = p := by
  cases p
  rfl
theorem sigma_mem_R0 {p : V × V} (hp : p ∈ R0) : sigma p ∈ R0 := by
  simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and, sigma] at *
  exact hp.symm
theorem sigma_fixed_point_free : ∀ p ∈ R0, sigma p ≠ p := by decide
def Aristas : Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 < p.2)
theorem card_Aristas : Aristas.card = 21 := by decide
/-- Triángulos (2-símplices) representados por ternas crecientes. -/
def Triangulos : Finset (V × V × V) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
theorem card_Triangulos : Triangulos.card = 35 := by decide
theorem orientacion_duplica_aristas : R0.card = 2 * Aristas.card := by decide
#print axioms card_vertices
#print axioms card_R0
#print axioms sigma_involutive
#print axioms sigma_mem_R0
#print axioms sigma_fixed_point_free
#print axioms card_Aristas
#print axioms card_Triangulos
#print axioms orientacion_duplica_aristas
end QCAL.Principia.Gradus01
