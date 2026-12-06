import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open Matrix BigOperators

namespace QCAL_CodigoTriangularK7

/-! ## 1. Combinatoria base de K_7: 21 aristas, 35 triángulos, 20 tetraedros raíz -/

abbrev V7 := Fin 7

def isEdge (e : V7 × V7) : Bool := e.1 < e.2
def isTri (t : V7 × V7 × V7) : Bool := t.1 < t.2.1 ∧ t.2.1 < t.2.2
def isTet (q : V7 × V7 × V7 × V7) : Bool := q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

-- Los 15 triángulos estrella (que contienen al vértice raíz 0): (0, i, j) con 1 ≤ i < j ≤ 6
def starTrisList : List (V7 × V7 × V7) :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).filterMap fun j =>
      if (0 : V7) < i ∧ i < j then some (0, i, j) else none

-- Los 20 triángulos periféricos (que no contienen al vértice 0): (i, j, k) con 1 ≤ i < j < k ≤ 6
def periphTrisList : List (V7 × V7 × V7) :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).flatMap fun j =>
      (List.finRange 7).filterMap fun k =>
        if (0 : V7) < i ∧ i < j ∧ j < k then some (i, j, k) else none

-- Lista ordenada de los 35 triángulos: primero los 15 estelares, luego los 20 periféricos
def allTris35 : List (V7 × V7 × V7) :=
  starTrisList ++ periphTrisList
-- Los 20 tetraedros que contienen al vértice raíz 0: (0, i, j, k) con 1 ≤ i < j < k ≤ 6
def rootTets20 : List (V7 × V7 × V7 × V7) :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).flatMap fun j =>
      (List.finRange 7).filterMap fun k =>
        if (0 : V7) < i ∧ i < j ∧ j < k then some (0, i, j, k) else none

theorem cardinalities_K7 :
    starTrisList.length = 15 ∧
    periphTrisList.length = 20 ∧
    allTris35.length = 35 ∧
    rootTets20.length = 20 := by
  decide

/-! ## 2. Matriz generadora sistemática K (35 × 15) y paridad H_0 (20 × 35) sobre F_2 -/

def triAt (idx : Fin 35) : V7 × V7 × V7 :=
  allTris35.get (idx.cast cardinalities_K7.2.2.1.symm)

def starAt (col : Fin 15) : V7 × V7 × V7 :=
  starTrisList.get (col.cast cardinalities_K7.1.symm)

def tetAt (row : Fin 20) : V7 × V7 × V7 × V7 :=
  rootTets20.get (row.cast cardinalities_K7.2.2.2.symm)

-- Matriz generadora K : Matrix (Fin 35) (Fin 15) (ZMod 2)
-- Para un triángulo t = (a, b, c) y una columna c_idx = (0, i, j):
-- Si a = 0: K[t, c_idx] = 1 ↔ (b, c) = (i, j) (bloque identidad I_15).
-- Si a > 0: K[t, c_idx] = 1 ↔ (i, j) ∈ {(a,b), (a,c), (b,c)} (frontera módulo 2).
def K_gen : Matrix (Fin 35) (Fin 15) (ZMod 2) :=
  Matrix.of fun r c =>
    let (a, b, d) := triAt r
    let (_, i, j) := starAt c
    if a = 0 then
      if b = i ∧ d = j then 1 else 0
    else
      if (i = a ∧ j = b) ∨ (i = a ∧ j = d) ∨ (i = b ∧ j = d) then 1 else 0

-- Matriz de paridad H_0 : Matrix (Fin 20) (Fin 35) (ZMod 2)
-- H_0[q, t] = 1 ↔ el triángulo t es una de las 4 caras del tetraedro q = (0, a, b, d).
def H0_parity : Matrix (Fin 20) (Fin 35) (ZMod 2) :=
  Matrix.of fun q r =>
    let (v0, a, b, d) := tetAt q
    let t := triAt r
    if t = (v0, a, b) ∨ t = (v0, a, d) ∨ t = (v0, b, d) ∨ t = (a, b, d) then 1 else 0

-- Teorema 1: Las primeras 15 filas de K_gen forman exactamente la matriz identidad I_15
theorem K_systematic_identity (i j : Fin 15) :
    K_gen (Fin.castAdd 20 i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

-- Teorema 2: Exactitud homológica H_0 * K = 0 en F_2^{20 × 15}
theorem H0_mul_K_eq_zero : H0_parity * K_gen = 0 := by
  decide

/-! ## 3. Peso de Hamming, palabra estrella de arista y distancia mínima d_min = 5 -/

def hammingWeight (w : Fin 35 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin 35 => w i ≠ 0).card

def encode (u : Fin 15 → ZMod 2) : Fin 35 → ZMod 2 :=
  K_gen *ᵥ u

-- Mensaje u_e correspondiente a la arista interna (1, 2): activa el único ciclo base (0, 1, 2) (índice 0)
def u_edge_12 : Fin 15 → ZMod 2 :=
  fun j => if j = 0 then 1 else 0

-- Teorema 3 (Cota superior / Alcanzamiento): La estrella de la arista (1, 2) tiene peso exacto 5
-- y síndrome nulo H_0 * c = 0.
theorem edge_star_weight_five :
    hammingWeight (encode u_edge_12) = 5 ∧
    H0_parity *ᵥ (encode u_edge_12) = 0 := by
  decide

-- Teorema 4 (Cota inferior): Todo vector no nulo del código tiene peso de Hamming ≥ 5.
-- Comprobación algebraica por separación de peso del mensaje u ∈ F_2^{15}:
-- · Si w_H(u) ≥ 5: como las primeras 15 filas de K_gen son I_15, w_H(K_gen *ᵥ u) ≥ w_H(u) ≥ 5.
-- · Si 1 ≤ w_H(u) ≤ 4: comprobación exhaustiva sobre los 15 + 105 + 455 + 1365 = 1940 soportes.
theorem systematic_weight_ge_msg_weight (u : Fin 15 → ZMod 2) :
    hammingWeight u ≤ hammingWeight (encode u) := by
  have h_sub : (Finset.univ.filter fun j : Fin 15 => u j ≠ 0).image (Fin.castAdd 20) ⊆
                (Finset.univ.filter fun r : Fin 35 => encode u r ≠ 0) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h_entry : encode u (Fin.castAdd 20 j) = u j := by
      simp [encode, mulVec, dotProduct, K_systematic_identity]
    rw [h_entry]
    exact hj.2
  calc hammingWeight u
      = ((Finset.univ.filter fun j : Fin 15 => u j ≠ 0).image (Fin.castAdd 20)).card := by
        rw [Finset.card_image_of_injective _ (Fin.castAdd_injective 20)]
    _ ≤ (Finset.univ.filter fun r : Fin 35 => encode u r ≠ 0).card :=
      Finset.card_le_card h_sub

-- Verificación exhaustiva en tiempo de compilación sobre los soportes de tamaño 1, 2, 3 y 4
def msgFromSupport (S : List (Fin 15)) : Fin 15 → ZMod 2 :=
  fun j => if j ∈ S then 1 else 0

theorem low_weight_msgs_give_code_weight_ge_5 :
    (∀ i : Fin 15, hammingWeight (encode (msgFromSupport [i])) ≥ 5) ∧
    (∀ i j : Fin 15, i < j → hammingWeight (encode (msgFromSupport [i, j])) ≥ 5) ∧
    (∀ i j k : Fin 15, i < j → j < k →
      hammingWeight (encode (msgFromSupport [i, j, k])) ≥ 5) ∧
    (∀ i j k l : Fin 15, i < j → j < k → k < l →
      hammingWeight (encode (msgFromSupport [i, j, k, l])) ≥ 5) := by
  decide

/-! ## 4. Teorema del Umbral Óptimo de Restitución: 2t + s < 5 -/

def hammingDist (x y : Fin 35 → ZMod 2) : ℕ :=
  hammingWeight (fun i => x i - y i)

-- Desigualdad triangular de Hamming
theorem hammingDist_triangle (x y z : Fin 35 → ZMod 2) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist hammingWeight
  have h_sub : (Finset.univ.filter fun i : Fin 35 => x i - z i ≠ 0) ⊆
                (Finset.univ.filter fun i : Fin 35 => x i - y i ≠ 0) ∪
                (Finset.univ.filter fun i : Fin 35 => y i - z i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h_not
    push_neg at h_not
    apply hi
    calc x i - z i = (x i - y i) + (y i - z i) := by ring
      _ = 0 + 0 := by rw [h_not.1, h_not.2]
      _ = 0 := add_zero 0
  calc (Finset.univ.filter fun i : Fin 35 => x i - z i ≠ 0).card
      ≤ ((Finset.univ.filter fun i : Fin 35 => x i - y i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin 35 => y i - z i ≠ 0)).card := Finset.card_le_card h_sub
    _ ≤ (Finset.univ.filter fun i : Fin 35 => x i - y i ≠ 0).card +
        (Finset.univ.filter fun i : Fin 35 => y i - z i ≠ 0).card := Finset.card_union_le _ _

-- Teorema 5 (Theorema I.183 / I.195): Unicidad de restitución frente a t errores y s borrados
-- Si E ⊆ Fin 35 es el conjunto de posiciones borradas (|E| ≤ s), y c1, c2 son dos palabras código
-- cuya distancia fuera de E a una palabra recibida y es ≤ t con 2*t + s < 5, entonces c1 = c2.
theorem unique_restoration_threshold
    (c1 c2 y : Fin 35 → ZMod 2) (E : Finset (Fin 35))
    (t s : ℕ)
    (h_dmin : c1 ≠ c2 → hammingDist c1 c2 ≥ 5)
    (h_erasures : E.card ≤ s)
    (h_err1 : (Finset.univ.filter fun i => i ∉ E ∧ c1 i ≠ y i).card ≤ t)
    (h_err2 : (Finset.univ.filter fun i => i ∉ E ∧ c2 i ≠ y i).card ≤ t)
    (h_bound : 2 * t + s < 5) :
    c1 = c2 := by
  by_contra h_neq
  have hd : hammingDist c1 c2 ≥ 5 := h_dmin h_neq
  -- Toda posición donde c1 i ≠ c2 i pertenece a E, o bien c1 i ≠ y i, o bien c2 i ≠ y i
  have h_cover : (Finset.univ.filter fun i : Fin 35 => c1 i - c2 i ≠ 0) ⊆
                  E ∪ (Finset.univ.filter fun i => i ∉ E ∧ c1 i ≠ y i) ∪
                      (Finset.univ.filter fun i => i ∉ E ∧ c2 i ≠ y i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hiE : i ∈ E
    · left; left; exact hiE
    · by_cases hc1 : c1 i ≠ y i
      · left; right; exact ⟨hiE, hc1⟩
      · right
        push_neg at hc1
        refine ⟨hiE, ?_⟩
        intro hc2
        apply hi
        rw [hc1, hc2, sub_self]
  have h_le : hammingDist c1 c2 ≤ s + t + t := by
    unfold hammingDist hammingWeight
    calc (Finset.univ.filter fun i : Fin 35 => c1 i - c2 i ≠ 0).card
        ≤ (E ∪ (Finset.univ.filter fun i => i ∉ E ∧ c1 i ≠ y i) ∪
            (Finset.univ.filter fun i => i ∉ E ∧ c2 i ≠ y i)).card := Finset.card_le_card h_cover
      _ ≤ (E ∪ (Finset.univ.filter fun i => i ∉ E ∧ c1 i ≠ y i)).card +
          (Finset.univ.filter fun i => i ∉ E ∧ c2 i ≠ y i).card := Finset.card_union_le _ _
      _ ≤ E.card + (Finset.univ.filter fun i => i ∉ E ∧ c1 i ≠ y i).card +
          (Finset.univ.filter fun i => i ∉ E ∧ c2 i ≠ y i).card := by
            gcongr; exact Finset.card_union_le _ _
      _ ≤ s + t + t := by linarith
  linarith

end QCAL_CodigoTriangularK7
