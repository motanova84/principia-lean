import Mathlib
/-!
# GRADUS II.094 — Synthesis Ergodica
Autor: José Manuel Mota Burruezo
Reconstructed candidate; compilation pending.
The integration identity and infinite modal limit are explicit dependencies
to be discharged by II.092–093. No unconditional RH or NS3D claim.
-/
noncomputable section
namespace QCAL.Gradus094
open Filter Topology MeasureTheory intervalIntegral

abbrev HilbertL2 := lp (fun _ : ℕ => ℂ) 2

def temporalMean (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, F t

def modalMean (a T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, Real.cos (t*a)

def zeroMass (g w : ℕ → ℝ) : ℝ :=
  ∑' k, if g k = 0 then w k else 0

def spectralCorrelation (g w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k, Real.cos (t*g k)*w k

theorem mean_identity (g w : ℕ → ℝ)
    (hIntegral : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, spectralCorrelation g w t) =
        ∑' k, (∫ t in (0 : ℝ)..T, Real.cos (t*g k))*w k)
    (T : ℝ) :
    temporalMean (spectralCorrelation g w) T =
      ∑' k, modalMean (g k) T * w k := by
  unfold temporalMean
  rw [hIntegral, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold modalMean
  ring

theorem temporal_limit (g w : ℕ → ℝ)
    (hIntegral : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, spectralCorrelation g w t) =
        ∑' k, (∫ t in (0 : ℝ)..T, Real.cos (t*g k))*w k)
    (hLimit : Tendsto (fun T : ℝ => ∑' k, modalMean (g k) T * w k)
      atTop (𝓝 (zeroMass g w))) :
    Tendsto (temporalMean (spectralCorrelation g w)) atTop (𝓝 (zeroMass g w)) := by
  have he : temporalMean (spectralCorrelation g w) =
      fun T => ∑' k, modalMean (g k) T * w k := by
    funext T
    exact mean_identity g w hIntegral T
  rw [he]
  exact hLimit

theorem zero_mass (g w : ℕ → ℝ) (hg : ∀ k, g k ≠ 0) : zeroMass g w = 0 := by
  unfold zeroMass
  simp [hg]

theorem state_limit (g : ℕ → ℝ) (u : HilbertL2) (F : ℝ → ℝ)
    (hF : ∀ t, F t = spectralCorrelation g (fun k => ‖u k‖^2) t)
    (hIntegral : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, spectralCorrelation g (fun k => ‖u k‖^2) t) =
        ∑' k, (∫ t in (0 : ℝ)..T, Real.cos (t*g k))*‖u k‖^2)
    (hLimit : Tendsto (fun T : ℝ => ∑' k, modalMean (g k) T * ‖u k‖^2)
      atTop (𝓝 (zeroMass g (fun k => ‖u k‖^2)))) :
    Tendsto (temporalMean F) atTop (𝓝 (zeroMass g (fun k => ‖u k‖^2))) := by
  have he : F = spectralCorrelation g (fun k => ‖u k‖^2) := funext hF
  rw [he]
  exact temporal_limit g _ hIntegral hLimit

theorem conditional_balance (rho : ℂ) (a P nu D dE : ℝ)
    (hplom : rho = (1/2 : ℂ) + Complex.I * (a : ℂ))
    (hNS : max 0 (P - nu*D) = 0)
    (hbal : dE + nu*D ≤ P) :
    rho.re = 1/2 ∧ ((rho.re-1/2)*Real.goldenRatio)^2 = 0 ∧ dE ≤ 0 := by
  have hr : rho.re = 1/2 := by rw [hplom]; simp
  have hp : P-nu*D ≤ max 0 (P-nu*D) := le_max_right _ _
  refine ⟨hr, ?_, ?_⟩
  · rw [hr]; ring
  · linarith

#print axioms mean_identity
#print axioms temporal_limit
#print axioms zero_mass
#print axioms state_limit
#print axioms conditional_balance
end QCAL.Gradus094
