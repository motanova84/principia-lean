import Mathlib
noncomputable section
namespace QCAL.LocalitasAdUniversalitatem
theorem dual_product (v : ℝ) : Real.exp v * Real.exp (-v)=1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
theorem bilateral_square_identity (v : ℝ) :
    (Real.exp (v/2)-Real.exp (-v/2))^2 = Real.exp v+Real.exp (-v)-2 := by
  have hp : Real.exp (v/2)*Real.exp (-v/2)=1 := by
    rw [← Real.exp_add, show v/2 + -v/2=0 by ring, Real.exp_zero]
  have ha : Real.exp (v/2)^2=Real.exp v := by
    rw [pow_two, ← Real.exp_add]
    congr 1 <;> ring
  have hb : Real.exp (-v/2)^2=Real.exp (-v) := by
    rw [pow_two, ← Real.exp_add]
    congr 1 <;> ring
  calc
    _ = Real.exp (v/2)^2+Real.exp (-v/2)^2-2*(Real.exp (v/2)*Real.exp (-v/2)) := by ring
    _ = _ := by rw [ha,hb,hp]; ring
theorem bilateral_coercivity (v : ℝ) : 1≤(Real.exp v+Real.exp (-v))/2 := by
  have h := sq_nonneg (Real.exp (v/2)-Real.exp (-v/2))
  rw [bilateral_square_identity] at h
  linarith
theorem weighted_coercivity (v N : ℝ) (hN : 0≤N) :
    N≤((Real.exp v+Real.exp (-v))/2)*N := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (bilateral_coercivity v) hN
theorem positive_diagonal_insufficient : ∃ a b d : ℝ, 0<a ∧ 0<d ∧ a*d-b^2<0 := by
  exact ⟨1,2,1,by norm_num,by norm_num,by norm_num⟩
theorem schur_identity (a b d x y : ℝ) :
    a*(a*x^2+2*b*x*y+d*y^2)=(a*x+b*y)^2+(a*d-b^2)*y^2 := by ring
theorem schur_nonnegative (a b d x y : ℝ) (ha : 0<a) (hdet : 0≤a*d-b^2) :
    0≤a*x^2+2*b*x*y+d*y^2 := by
  have h : 0≤a*(a*x^2+2*b*x*y+d*y^2) := by
    rw [schur_identity]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  by_contra hn
  have hn' : a*x^2+2*b*x*y+d*y^2<0 := lt_of_not_ge hn
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg ha hn')
theorem kernel_obstructs_coercivity (c N Q : ℝ) (hc : 0<c) (hN : 0<N)
    (hQ : Q=0) (hBound : c*N≤Q) : False := by
  rw [hQ] at hBound
  exact (not_le_of_gt (mul_pos hc hN)) hBound
theorem separate_sector_consequences (rho : ℂ) (gold P c D dE : ℝ)
    (hg : gold≠0) (hSpectral : ((rho.re-1/2)*gold)^2=0)
    (hHydro : P≤c*D) (hBalance : dE+c*D≤P) : rho.re=(1/2:ℝ) ∧ dE≤0 := by
  have hp : (rho.re-1/2)*gold=0 := by nlinarith
  have hz : rho.re-1/2=0 := (mul_eq_zero.mp hp).resolve_right hg
  exact ⟨by linarith,by linarith⟩
#print axioms dual_product
#print axioms bilateral_square_identity
#print axioms bilateral_coercivity
#print axioms weighted_coercivity
#print axioms positive_diagonal_insufficient
#print axioms schur_identity
#print axioms schur_nonnegative
#print axioms kernel_obstructs_coercivity
#print axioms separate_sector_consequences
end QCAL.LocalitasAdUniversalitatem
