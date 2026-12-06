import Mathlib
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open Matrix BigOperators

namespace QCAL_CodigoTriangularK7_Candidate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## 1. Combinatoria base de K_7: 21 aristas, 35 triángulos, 20 tetraedros raíz -/

abbrev V7 := Fin 7

def isEdge (e : V7 × V7) : Bool := decide (e.1 < e.2)
def isTri (t : V7 × V7 × V7) : Bool := decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)
def isTet (q : V7 × V7 × V7 × V7) : Bool := decide (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)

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
  have h : ∀ i : Fin 20, ∀ j : Fin 15, (H0_parity * K_gen) i j = 0 := by decide
  ext i j
  exact h i j

/-! ## 3. Peso de Hamming, palabra estrella de arista y distancia mínima d_min = 5 -/

def hammingWeight {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => w i ≠ 0).card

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
  constructor
  · decide
  · have h : ∀ i : Fin 20, (H0_parity *ᵥ (encode u_edge_12)) i = 0 := by decide
    funext i
    exact h i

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
      simp [encode, mulVec, dotProduct, K_systematic_identity, ite_mul]
    rw [h_entry]
    exact hj.2
  calc hammingWeight u
      = ((Finset.univ.filter fun j : Fin 15 => u j ≠ 0).image (Fin.castAdd 20)).card := by
        have hi : Function.Injective (Fin.castAdd 20 : Fin 15 → Fin 35) := by
          intro a b hab
          exact Fin.ext (congrArg (fun x : Fin 35 => x.val) hab)
        rw [Finset.card_image_of_injective _ hi]
        rfl
    _ ≤ (Finset.univ.filter fun r : Fin 35 => encode u r ≠ 0).card :=
      Finset.card_le_card h_sub

-- Verificación exhaustiva en tiempo de compilación sobre los soportes de tamaño 1, 2, 3 y 4
def msgFromSupport (S : List (Fin 15)) : Fin 15 → ZMod 2 :=
  fun j => if j ∈ S then 1 else 0

-- El enunciado de pesos bajos se conserva más abajo, tras la prueba global.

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

/-! ## 3bis. Cierre global mediante cinco grupos disjuntos de caras.
El bloque anterior de pesos bajos se conserva íntegro; esta prueba adicional
no depende de identificar exhaustivamente todos sus soportes. -/

def groups : Fin 35 → Fin 5 → Finset (Fin 35) :=
  ![![{0}, {1, 5, 15}, {2, 6, 16}, {3, 7, 17}, {4, 8, 18}],
    ![{1}, {0, 5, 15}, {2, 9, 19}, {3, 10, 20}, {4, 11, 21}],
    ![{2}, {0, 6, 16}, {1, 9, 19}, {3, 12, 22}, {4, 13, 23}],
    ![{3}, {0, 7, 17}, {1, 10, 20}, {2, 12, 22}, {4, 14, 24}],
    ![{4}, {0, 8, 18}, {1, 11, 21}, {2, 13, 23}, {3, 14, 24}],
    ![{5}, {0, 1, 15}, {6, 9, 25}, {7, 10, 26}, {8, 11, 27}],
    ![{6}, {0, 2, 16}, {5, 9, 25}, {7, 12, 28}, {8, 13, 29}],
    ![{7}, {0, 3, 17}, {5, 10, 26}, {6, 12, 28}, {8, 14, 30}],
    ![{8}, {0, 4, 18}, {5, 11, 27}, {6, 13, 29}, {7, 14, 30}],
    ![{9}, {1, 2, 19}, {5, 6, 25}, {10, 12, 31}, {11, 13, 32}],
    ![{10}, {1, 3, 20}, {5, 7, 26}, {9, 12, 31}, {11, 14, 33}],
    ![{11}, {1, 4, 21}, {5, 8, 27}, {9, 13, 32}, {10, 14, 33}],
    ![{12}, {2, 3, 22}, {6, 7, 28}, {9, 10, 31}, {13, 14, 34}],
    ![{13}, {2, 4, 23}, {6, 8, 29}, {9, 11, 32}, {12, 14, 34}],
    ![{14}, {3, 4, 24}, {7, 8, 30}, {10, 11, 33}, {12, 13, 34}],
    ![{15}, {0, 1, 5}, {16, 19, 25}, {17, 20, 26}, {18, 21, 27}],
    ![{16}, {0, 2, 6}, {15, 19, 25}, {17, 22, 28}, {18, 23, 29}],
    ![{17}, {0, 3, 7}, {15, 20, 26}, {16, 22, 28}, {18, 24, 30}],
    ![{18}, {0, 4, 8}, {15, 21, 27}, {16, 23, 29}, {17, 24, 30}],
    ![{19}, {1, 2, 9}, {15, 16, 25}, {20, 22, 31}, {21, 23, 32}],
    ![{20}, {1, 3, 10}, {15, 17, 26}, {19, 22, 31}, {21, 24, 33}],
    ![{21}, {1, 4, 11}, {15, 18, 27}, {19, 23, 32}, {20, 24, 33}],
    ![{22}, {2, 3, 12}, {16, 17, 28}, {19, 20, 31}, {23, 24, 34}],
    ![{23}, {2, 4, 13}, {16, 18, 29}, {19, 21, 32}, {22, 24, 34}],
    ![{24}, {3, 4, 14}, {17, 18, 30}, {20, 21, 33}, {22, 23, 34}],
    ![{25}, {5, 6, 9}, {15, 16, 19}, {26, 28, 31}, {27, 29, 32}],
    ![{26}, {5, 7, 10}, {15, 17, 20}, {25, 28, 31}, {27, 30, 33}],
    ![{27}, {5, 8, 11}, {15, 18, 21}, {25, 29, 32}, {26, 30, 33}],
    ![{28}, {6, 7, 12}, {16, 17, 22}, {25, 26, 31}, {29, 30, 34}],
    ![{29}, {6, 8, 13}, {16, 18, 23}, {25, 27, 32}, {28, 30, 34}],
    ![{30}, {7, 8, 14}, {17, 18, 24}, {26, 27, 33}, {28, 29, 34}],
    ![{31}, {9, 10, 12}, {19, 20, 22}, {25, 26, 28}, {32, 33, 34}],
    ![{32}, {9, 11, 13}, {19, 21, 23}, {25, 27, 29}, {31, 33, 34}],
    ![{33}, {10, 11, 14}, {20, 21, 24}, {26, 27, 30}, {31, 32, 34}],
    ![{34}, {12, 13, 14}, {22, 23, 24}, {28, 29, 30}, {31, 32, 33}]]

theorem groups_disjoint : ∀ (r : Fin 35) (i j : Fin 5), i ≠ j → Disjoint (groups r i) (groups r j) := by
  decide

theorem group_row_sum : ∀ (r : Fin 35) (j : Fin 5) (k : Fin 15),
    (∑ i ∈ groups r j, K_gen i k) = K_gen r k := by
  decide

theorem group_encode_sum (r : Fin 35) (j : Fin 5) (u : Fin 15 → ZMod 2) :
    (∑ i ∈ groups r j, encode u i) = encode u r := by
  simp only [encode, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_mul, group_row_sum]

theorem weight_ge_five_of_nonzero_coordinate (u : Fin 15 → ZMod 2)
    (r : Fin 35) (hr : encode u r ≠ 0) : 5 ≤ hammingWeight (encode u) := by
  classical
  have hex : ∀ j : Fin 5, ∃ i : Fin 35, i ∈ groups r j ∧ encode u i ≠ 0 := by
    intro j
    by_contra hn
    push_neg at hn
    have hz : (∑ i ∈ groups r j, encode u i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hn i hi
    exact hr ((group_encode_sum r j u).symm.trans hz)
  choose pick hpick_mem hpick_nz using hex
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne
    have hdis := groups_disjoint r i j hne
    exact (Finset.disjoint_left.mp hdis (hpick_mem i)) (by simpa [hij] using hpick_mem j)
  have hsub : (Finset.univ : Finset (Fin 5)).image pick ⊆
      Finset.univ.filter (fun i : Fin 35 => encode u i ≠ 0) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_nz j⟩
  calc 5 = ((Finset.univ : Finset (Fin 5)).image pick).card := by
         rw [Finset.card_image_of_injective _ hinj]
         simp
       _ ≤ hammingWeight (encode u) := Finset.card_le_card hsub

theorem encode_star_entry (u : Fin 15 → ZMod 2) (j : Fin 15) :
    encode u (Fin.castAdd 20 j) = u j := by
  classical
  simp [encode, mulVec, dotProduct, K_systematic_identity, ite_mul]

theorem triangle_code_min_distance_five (u : Fin 15 → ZMod 2) (hu : u ≠ 0) :
    hammingWeight (encode u) ≥ 5 := by
  have hex : ∃ j : Fin 15, u j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hu
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hex
  exact weight_ge_five_of_nonzero_coordinate u (Fin.castAdd 20 j) (by rwa [encode_star_entry])

theorem msgFromSupport_nonzero {S : List (Fin 15)} {j : Fin 15} (hj : j ∈ S) :
    msgFromSupport S ≠ 0 := by
  intro h
  have hval := congrFun h j
  simp [msgFromSupport, hj] at hval

theorem low_weight_msgs_give_code_weight_ge_5 :
    (∀ i : Fin 15, hammingWeight (encode (msgFromSupport [i])) ≥ 5) ∧
    (∀ i j : Fin 15, i < j → hammingWeight (encode (msgFromSupport [i, j])) ≥ 5) ∧
    (∀ i j k : Fin 15, i < j → j < k →
      hammingWeight (encode (msgFromSupport [i, j, k])) ≥ 5) ∧
    (∀ i j k l : Fin 15, i < j → j < k → k < l →
      hammingWeight (encode (msgFromSupport [i, j, k, l])) ≥ 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact triangle_code_min_distance_five _ (msgFromSupport_nonzero (j := i) (by simp))
  · intro i j hij
    exact triangle_code_min_distance_five _ (msgFromSupport_nonzero (j := i) (by simp))
  · intro i j k hij hjk
    exact triangle_code_min_distance_five _ (msgFromSupport_nonzero (j := i) (by simp))
  · intro i j k l hij hjk hkl
    exact triangle_code_min_distance_five _ (msgFromSupport_nonzero (j := i) (by simp))

theorem encode_injective : Function.Injective encode := by
  intro u v h
  funext j
  have hj := congrFun h (Fin.castAdd 20 j)
  simpa only [encode_star_entry] using hj

theorem encode_sub (u v : Fin 15 → ZMod 2) : encode (u - v) = encode u - encode v := by
  funext i
  simp only [encode, Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem code_distance (u v : Fin 15 → ZMod 2) (h : encode u ≠ encode v) :
    hammingDist (encode u) (encode v) ≥ 5 := by
  have huv : u ≠ v := fun he => h (congrArg encode he)
  have hw := triangle_code_min_distance_five (u - v) (sub_ne_zero.mpr huv)
  rw [encode_sub] at hw
  exact hw

-- Matriz de paridad: identidad en las veinte caras periféricas.
theorem H0_periph_identity (i j : Fin 20) :
    H0_parity i (Fin.natAdd 15 j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem encode_syndrome (u : Fin 15 → ZMod 2) : H0_parity *ᵥ encode u = 0 := by
  funext i
  change (∑ j : Fin 35, H0_parity i j * (∑ k : Fin 15, K_gen j k * u k)) = 0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [← mul_assoc, ← Finset.sum_mul]
  have hh := congrFun (congrFun H0_mul_K_eq_zero i) k
  change (∑ j : Fin 35, H0_parity i j * K_gen j k) = 0 at hh
  rw [hh, zero_mul]

-- Reciprocidad de la forma sistemática: im K = ker H0.
theorem syndrome_zero_iff_encoded (c : Fin 35 → ZMod 2) :
    H0_parity *ᵥ c = 0 ↔ ∃ u : Fin 15 → ZMod 2, encode u = c := by
  constructor
  · intro hc
    let u : Fin 15 → ZMod 2 := fun i => c (Fin.castAdd 20 i)
    let d : Fin 35 → ZMod 2 := c - encode u
    have hs (i : Fin 15) : d (Fin.castAdd 20 i) = 0 := by
      simp [d, u, Pi.sub_apply, encode_star_entry]
    have hd : H0_parity *ᵥ d = 0 := by
      funext j
      change (∑ r : Fin 35, H0_parity j r * (c r - encode u r)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hcj := congrFun hc j
      have huj := congrFun (encode_syndrome u) j
      change (∑ r : Fin 35, H0_parity j r * c r) = 0 at hcj
      change (∑ r : Fin 35, H0_parity j r * encode u r) = 0 at huj
      rw [hcj, huj, sub_self]
    have hp (j : Fin 20) : d (Fin.natAdd 15 j) = 0 := by
      have h := congrFun hd j
      change (∑ r : Fin (15 + 20), H0_parity j r * d r) = 0 at h
      rw [Fin.sum_univ_add] at h
      simpa [hs, H0_periph_identity, ite_mul] using h
    have hz : d = 0 := by
      funext r
      exact Fin.addCases (motive := fun r : Fin (15 + 20) => d r = 0) hs hp r
    exact ⟨u, (sub_eq_zero.mp (show c - encode u = 0 from hz)).symm⟩
  · rintro ⟨u, rfl⟩
    exact encode_syndrome u

theorem code_card : Nat.card (Set.range encode) = 32768 := by
  rw [← Nat.card_congr (Equiv.ofInjective encode encode_injective), Nat.card_eq_fintype_card]
  simp [Fintype.card_fun, ZMod.card]

theorem unique_restoration_for_code
    (u v : Fin 15 → ZMod 2) (y : Fin 35 → ZMod 2) (E : Finset (Fin 35))
    (t s : ℕ) (h_erasures : E.card ≤ s)
    (h_err1 : (Finset.univ.filter fun i => i ∉ E ∧ encode u i ≠ y i).card ≤ t)
    (h_err2 : (Finset.univ.filter fun i => i ∉ E ∧ encode v i ≠ y i).card ≤ t)
    (h_bound : 2 * t + s < 5) : u = v := by
  apply encode_injective
  exact unique_restoration_threshold (encode u) (encode v) y E t s
    (code_distance u v) h_erasures h_err1 h_err2 h_bound

#print axioms cardinalities_K7
#print axioms K_systematic_identity
#print axioms H0_mul_K_eq_zero
#print axioms edge_star_weight_five
#print axioms systematic_weight_ge_msg_weight
#print axioms low_weight_msgs_give_code_weight_ge_5
#print axioms hammingDist_triangle
#print axioms unique_restoration_threshold
#print axioms triangle_code_min_distance_five
#print axioms code_distance
#print axioms encode_syndrome
#print axioms syndrome_zero_iff_encoded
#print axioms code_card
#print axioms unique_restoration_for_code

end QCAL_CodigoTriangularK7_Candidate
