import Mathlib

/-!
# Principia Relatio — Mensa Cedrina (candidato)

Certificado finito de identidades del capítulo U.XVII–XXX.
No se ha compilado este archivo en el entorno de creación.
La demostración abstracta del cociente de retículos, la teoría espectral,
y la distancia mínima están en el tratado; no se afirma que estas pruebas
finitas formalicen por sí solas esos teoremas completos.
-/

open scoped BigOperators
namespace Principia.Relatio.MensaCedrina

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def edges : Fin 21 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def triangles : Fin 35 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 2, 3), (0, 2, 4),
    (0, 2, 5), (0, 2, 6), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6),
    (0, 5, 6), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4), (1, 3, 5),
    (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6), (2, 3, 4), (2, 3, 5), (2, 3, 6),
    (2, 4, 5), (2, 4, 6), (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)]

def star : Fin 15 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6),
    (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 3, 4),
    (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6), (0, 5, 6)]

def incidence (i : Fin 7) (e : Fin 21) : ℤ :=
  if i = (edges e).1 then -1
  else if i = (edges e).2 then 1 else 0

def M (j e : Fin 21) : ℤ :=
  (if j = e then 7 else 0) -
    ∑ i : Fin 7, incidence i j * incidence i e

def triangleVec (t : Fin 7 × Fin 7 × Fin 7) (e : Fin 21) : ℤ :=
  let (a, b, c) := t
  if edges e = (a, b) ∨ edges e = (b, c) then 1
  else if edges e = (a, c) then -1 else 0

def parity (x : Fin 21 → ℤ) : ℤ := (∑ e : Fin 21, x e) % 2

def chord (j : Fin 15) : Fin 21 := ⟨j.val + 6, by omega⟩

theorem incidence_balance : ∀ e : Fin 21,
    (∑ i : Fin 7, incidence i e) = 0 := by decide

theorem focal_coordinate : ∀ e : Fin 21, M e e = 5 := by decide

theorem focal_cycles : ∀ e : Fin 21, ∀ i : Fin 7,
    (∑ j : Fin 21, incidence i j * M j e) = 0 := by decide

theorem focal_norm : ∀ e : Fin 21,
    (∑ j : Fin 21, (M j e)^2) = 35 := by decide

theorem focal_primitive_witness : ∀ e : Fin 21,
    ∃ j : Fin 21, M j e = 1 ∨ M j e = -1 := by decide

theorem focal_odd : ∀ e : Fin 21,
    parity (fun j => M j e) = 1 := by decide

theorem bilateral_norm : ∀ e : Fin 21,
    (∑ j : Fin 21, (2 * M j e)^2) = 140 := by decide

theorem triangular_cycles : ∀ t : Fin 35, ∀ i : Fin 7,
    (∑ e : Fin 21, incidence i e * triangleVec (triangles t) e) = 0 := by decide

theorem triangular_norm : ∀ t : Fin 35,
    (∑ e : Fin 21, (triangleVec (triangles t) e)^2) = 3 := by decide

theorem triangular_odd : ∀ t : Fin 35,
    parity (triangleVec (triangles t)) = 1 := by decide

theorem star_chord_identity : ∀ i j : Fin 15,
    triangleVec (star j) (chord i) = (if i = j then 1 else 0) := by decide

theorem evaluation_surjective_witness : ∀ e : Fin 21,
    ∃ j : Fin 15, triangleVec (star j) e = 1 ∨
                  triangleVec (star j) e = -1 := by decide

-- Algebra de la normalización por un funcional p con p(v_e)=1.
-- a=f(x), b=f(v_e), c=p(x). Cambiar f por f+p no cambia f_0(x).
theorem normalized_complement : ∀ a b c : ZMod 2,
    (a+c)+(b+1)*c = a+b*c := by decide

theorem normalized_focal_zero : ∀ b : ZMod 2, b+b*1 = 0 := by decide

theorem parity_projection : ∀ a : ZMod 2, a+a*1 = 0 := by decide

theorem determinant_arithmetic : (35 : ℤ) * 12005 = 25 * 7^5 := by decide

theorem bilateral_cardinality : (2 : ℕ)^14 = 16384 := by decide

#print axioms incidence_balance
#print axioms focal_coordinate
#print axioms focal_cycles
#print axioms focal_norm
#print axioms focal_primitive_witness
#print axioms focal_odd
#print axioms bilateral_norm
#print axioms triangular_cycles
#print axioms triangular_norm
#print axioms triangular_odd
#print axioms star_chord_identity
#print axioms evaluation_surjective_witness
#print axioms normalized_complement
#print axioms normalized_focal_zero
#print axioms parity_projection
#print axioms determinant_arithmetic
#print axioms bilateral_cardinality

end Principia.Relatio.MensaCedrina
