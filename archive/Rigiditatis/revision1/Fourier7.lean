import Mathlib

/-! Fourier7 — Candidato formal. Se especifica el carácter aditivo primitivo
por sus propiedades algebraicas estándar; la realización exponencial, el
cálculo analítico de la traza y su interpretación espectral se prueban en el
tratado. No se presupone la ortogonalidad ni la cuarta potencia. -/
namespace QCAL_Fourier7_Candidate
open Matrix BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev U := Fin 5 → ZMod 7

def bilinear (x y : U) : ZMod 7 :=
  (∑ j : Fin 5, x j * y j) + (∑ j : Fin 5, x j) * (∑ j : Fin 5, y j)

def basisVector (j : Fin 5) : U := fun k => if k = j then 1 else 0

theorem card_U : Fintype.card U = 16807 := by decide

theorem bilinear_symm (x y : U) : bilinear x y = bilinear y x := by
  simp [bilinear, mul_comm]

theorem bilinear_add_right (x y z : U) :
    bilinear x (y + z) = bilinear x y + bilinear x z := by
  simp only [bilinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem bilinear_add_left (x y z : U) :
    bilinear (x + y) z = bilinear x z + bilinear y z := by
  rw [bilinear_symm (x + y) z, bilinear_add_right, bilinear_symm z x, bilinear_symm z y]

theorem bilinear_zero_left (y : U) : bilinear 0 y = 0 := by
  simp [bilinear]

theorem bilinear_neg_left (x y : U) : bilinear (-x) y = -bilinear x y := by
  have h := bilinear_add_left (-x) x y
  rw [neg_add_cancel, bilinear_zero_left] at h
  calc bilinear (-x) y = (bilinear (-x) y + bilinear x y) - bilinear x y := by abel
       _ = -bilinear x y := by rw [← h, zero_sub]

theorem bilinear_basis (x : U) (j : Fin 5) :
    bilinear x (basisVector j) = x j + ∑ k : Fin 5, x k := by
  classical
  simp [bilinear, basisVector, mul_ite]

theorem nondegenerate_basis (x : U) (hx : x ≠ 0) :
    ∃ j : Fin 5, bilinear x (basisVector j) ≠ 0 := by
  by_contra hn
  push_neg at hn
  have h (j : Fin 5) : x j + (∑ k : Fin 5, x k) = 0 := by
    rw [← bilinear_basis]
    exact hn j
  let S : ZMod 7 := ∑ k : Fin 5, x k
  have hS : S = x 0 + x 1 + x 2 + x 3 + x 4 := by
    simp [S, Fin.sum_univ_succ]
    <;> ring
  have h0 : x 0 + S = 0 := h 0
  have h1 : x 1 + S = 0 := h 1
  have h2 : x 2 + S = 0 := h 2
  have h3 : x 3 + S = 0 := h 3
  have h4 : x 4 + S = 0 := h 4
  have h6 : (6 : ZMod 7) * S = 0 := by
    linear_combination h0 + h1 + h2 + h3 + h4 + hS
  have hz : S = 0 := (mul_eq_zero.mp h6).resolve_left (by decide)
  apply hx
  funext j
  have hj : x j + S = 0 := h j
  simpa [hz] using hj

structure PrimitiveCharacter where
  chi : ZMod 7 → ℂ
  zero : chi 0 = 1
  add : ∀ a b, chi (a + b) = chi a * chi b
  faithful : ∀ a, a ≠ 0 → chi a ≠ 1
  conjugate : ∀ a, star (chi a) = chi (-a)

theorem character_orthogonality (c : PrimitiveCharacter) (x : U) :
    (∑ y : U, c.chi (bilinear x y)) = if x = 0 then (16807 : ℂ) else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [bilinear_zero_left, c.zero, card_U]
  · obtain ⟨j, hj⟩ := nondegenerate_basis x hx
    let a : U := basisVector j
    let A : ℂ := ∑ y : U, c.chi (bilinear x y)
    let shift : U ≃ U :=
      { toFun := fun y => y + a
        invFun := fun y => y - a
        left_inv := by intro y; exact add_sub_cancel_right y a
        right_inv := by intro y; exact sub_add_cancel y a }
    have hshift : (∑ y : U, c.chi (bilinear x (y + a))) = A := by
      exact Equiv.sum_comp shift (fun y => c.chi (bilinear x y))
    have hmul : (∑ y : U, c.chi (bilinear x (y + a))) = A * c.chi (bilinear x a) := by
      simp only [bilinear_add_right, c.add, A, Finset.sum_mul]
    have hp : A * (c.chi (bilinear x a) - 1) = 0 := by
      rw [mul_sub, mul_one, ← hmul, hshift, sub_self]
    have hA : A = 0 := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr (c.faithful _ hj))
    simpa [hx, A] using hA

def Fourier (c : PrimitiveCharacter) (a : ℂ) : Matrix U U ℂ :=
  Matrix.of fun x y => a * c.chi (bilinear x y)

def reflection : Matrix U U ℂ := Matrix.of fun x z => if z = -x then 1 else 0

theorem Fourier_square (c : PrimitiveCharacter) (a : ℂ) (ha : a * a * 16807 = 1) :
    Fourier c a * Fourier c a = reflection := by
  classical
  ext x z
  change (∑ y : U, (a * c.chi (bilinear x y)) * (a * c.chi (bilinear y z))) =
    (if z = -x then 1 else 0)
  calc
    _ = ∑ y : U, (a * a) * c.chi (bilinear (x + z) y) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [bilinear_add_left, c.add, bilinear_symm z y]
      ring
    _ = (a * a) * (if x + z = 0 then 16807 else 0) := by
      rw [← Finset.mul_sum, character_orthogonality]
    _ = _ := by
      by_cases h : z = -x
      · have hz : x + z = 0 := by simp [h]
        simp [h, hz, ha]
      · have hz : x + z ≠ 0 := by
          intro he
          apply h
          calc z = (x + z) - x := by abel
               _ = -x := by rw [he, zero_sub]
        simp [h, hz]

theorem reflection_square : reflection * reflection = 1 := by
  classical
  ext x z
  change (∑ y : U, reflection x y * reflection y z) = (1 : Matrix U U ℂ) x z
  rw [Finset.sum_eq_single (-x)]
  · simp [reflection, Matrix.one_apply, eq_comm]
  · intro y hy hne
    simp [reflection, hne]
  · simp

theorem Fourier_fourth_power (c : PrimitiveCharacter) (a : ℂ) (ha : a * a * 16807 = 1) :
    (Fourier c a)^4 = 1 := by
  calc
    _ = (Fourier c a * Fourier c a) * (Fourier c a * Fourier c a) := by noncomm_ring
    _ = reflection * reflection := by rw [Fourier_square c a ha]
    _ = 1 := reflection_square

theorem Fourier_unitary (c : PrimitiveCharacter) (a : ℂ) (ha : a * a * 16807 = 1)
    (har : star a = a) : (Fourier c a)ᴴ * Fourier c a = 1 := by
  classical
  ext x z
  change (∑ y : U, star (a * c.chi (bilinear y x)) * (a * c.chi (bilinear y z))) =
    (1 : Matrix U U ℂ) x z
  calc
    _ = ∑ y : U, (a * a) * c.chi (bilinear (-x + z) y) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [show star (a * c.chi (bilinear y x)) = star (c.chi (bilinear y x)) * star a by
        exact star_mul _ _, har, c.conjugate, bilinear_add_left, bilinear_neg_left, c.add,
        bilinear_symm x y, bilinear_symm z y]
      ring
    _ = (a * a) * (if -x + z = 0 then 16807 else 0) := by
      rw [← Finset.mul_sum, character_orthogonality]
    _ = _ := by
      by_cases h : x = z
      · subst z
        simp [Matrix.one_apply, ha]
      · have hz : -x + z ≠ 0 := by
          intro he
          apply h
          calc x = x + (-x + z) := by rw [he, add_zero]
               _ = z := by abel
        simp [hz, h, Matrix.one_apply, eq_comm]

-- Certificado diagonal de la forma I+J sobre F7. La prueba analítica
-- usa la transformación invertible L^T para convertir los conteos.
def gram5 : Matrix (Fin 5) (Fin 5) (ZMod 7) :=
  Matrix.of fun i j => if i = j then 2 else 1

def lower5 : Matrix (Fin 5) (Fin 5) (ZMod 7) :=
  !![1,0,0,0,0;4,1,0,0,0;4,5,1,0,0;4,5,2,1,0;4,5,2,3,1]

def diag5 : Fin 5 → ZMod 7 := ![2,5,6,3,4]

theorem gauss_diagonal_certificate : gram5 = lower5 * Matrix.diagonal diag5 * lower5.transpose := by
  have h : ∀ i j : Fin 5, gram5 i j = (lower5 * Matrix.diagonal diag5 * lower5.transpose) i j := by decide
  ext i j
  exact h i j

def squareCounts (d r : ZMod 7) : ℕ :=
  (Finset.univ.filter fun a : ZMod 7 => d * a * a = r).card

def convolve (p q : ZMod 7 → ℕ) (r : ZMod 7) : ℕ :=
  ∑ a : ZMod 7, p a * q (r - a)

def gaussCounts : ZMod 7 → ℕ :=
  convolve (convolve (convolve (convolve (squareCounts 2) (squareCounts 5))
    (squareCounts 6)) (squareCounts 3)) (squareCounts 4)

def expectedCounts (r : ZMod 7) : ℕ :=
  if r = 0 then 2401 else if r = 1 ∨ r = 2 ∨ r = 4 then 2352 else 2450

-- Certificados de convolución por etapas, evitando una expansión de 7^5 términos.
def stage2 (r : ZMod 7) : ℕ := if r = 0 then 13 else 6
def stage3 (r : ZMod 7) : ℕ := if r = 0 then 49 else if r = 1 ∨ r = 2 ∨ r = 4 then 42 else 56
def stage4 (r : ZMod 7) : ℕ := if r = 0 then 301 else 350

theorem stage2_cert : convolve (squareCounts 2) (squareCounts 5) = stage2 := by
  have h : ∀ r : ZMod 7, convolve (squareCounts 2) (squareCounts 5) r = stage2 r := by decide
  funext r
  exact h r

theorem stage3_cert : convolve stage2 (squareCounts 6) = stage3 := by
  have h : ∀ r : ZMod 7, convolve stage2 (squareCounts 6) r = stage3 r := by decide
  funext r
  exact h r

theorem stage4_cert : convolve stage3 (squareCounts 3) = stage4 := by
  have h : ∀ r : ZMod 7, convolve stage3 (squareCounts 3) r = stage4 r := by decide
  funext r
  exact h r

theorem stage5_cert : convolve stage4 (squareCounts 4) = expectedCounts := by
  have h : ∀ r : ZMod 7, convolve stage4 (squareCounts 4) r = expectedCounts r := by decide
  funext r
  exact h r

theorem gauss_counts_certificate : ∀ r : ZMod 7, gaussCounts r = expectedCounts r := by
  intro r
  rw [gaussCounts, stage2_cert, stage3_cert, stage4_cert, stage5_cert]

-- Aritmética de multiplicidades: las hipótesis son las trazas calculadas
-- analíticamente, no una formalización de la teoría espectral compleja.
theorem multiplicities_positive_kernel (a b c d : ℤ)
    (hN : a + b + c + d = 16807) (hRe : a - b = 0)
    (hIm : c - d = -1) (h2 : a + b - c - d = 1) :
    a = 4202 ∧ b = 4202 ∧ c = 4201 ∧ d = 4202 := by omega

theorem multiplicities_negative_kernel (a b c d : ℤ)
    (hN : a + b + c + d = 16807) (hRe : a - b = 0)
    (hIm : c - d = 1) (h2 : a + b - c - d = 1) :
    a = 4202 ∧ b = 4202 ∧ c = 4202 ∧ d = 4201 := by omega

#print axioms character_orthogonality
#print axioms Fourier_square
#print axioms Fourier_fourth_power
#print axioms Fourier_unitary
#print axioms gauss_diagonal_certificate
#print axioms gauss_counts_certificate
#print axioms multiplicities_positive_kernel
#print axioms multiplicities_negative_kernel
end QCAL_Fourier7_Candidate
