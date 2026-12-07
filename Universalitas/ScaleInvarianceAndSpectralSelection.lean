import Mathlib
/-! II.046 — Selectio Spectralis. JMMB · QCAL.
No independent derivation of the numerical frequency is claimed. -/
noncomputable section
namespace QCAL.ScaleInvarianceAndSpectralSelection
def f0 : ℝ := 1417001/10000
def coherence : ℝ := 999999/1000000
theorem upper_ratio_invariant (f lam phi : ℝ) (hf : 0<f) (hl : 0<lam) :
    (lam*f*phi)/(lam*f)=(f*phi)/f := by
  field_simp [ne_of_gt hf, ne_of_gt hl] <;> ring
theorem lower_ratio_invariant (f lam phi : ℝ) (hf : 0<f) (hl : 0<lam)
    (hp : phi ≠ 0) : ((lam*f)/phi)/(lam*f)=(f/phi)/f := by
  field_simp [ne_of_gt hf, ne_of_gt hl, hp] <;> ring
theorem coherence_ratio_invariant (f lam psi : ℝ) (hf : 0<f) (hl : 0<lam) :
    ((1-psi)*(lam*f))/(lam*f)=((1-psi)*f)/f := by
  field_simp [ne_of_gt hf, ne_of_gt hl] <;> ring
theorem dilation_transitive (f g : ℝ) (hf : 0<f) (hg : 0<g) :
    ∃ lam : ℝ, 0<lam ∧ lam*f=g := by
  refine ⟨g/f,div_pos hg hf,?_⟩
  field_simp [ne_of_gt hf]
theorem invariant_constant (F : ℝ → ℝ)
    (hinv : ∀ f lam : ℝ, 0<f → 0<lam → F (lam*f)=F f)
    (f g : ℝ) (hf : 0<f) (hg : 0<g) : F g=F f := by
  obtain ⟨lam,hl,heq⟩ := dilation_transitive f g hf hg
  calc
    F g = F (lam*f) := by rw [heq]
    _ = F f := hinv f lam hf hl
theorem no_absolute_scale_from_invariance (F : ℝ → ℝ)
    (hinv : ∀ f lam : ℝ, 0<f → 0<lam → F (lam*f)=F f)
    (root : ℝ) (hr : 0<root) (hzero : F root=0) :
    ∀ f : ℝ, 0<f → F f=0 := by
  intro f hf
  rw [invariant_constant F hinv root f hr hf]
  exact hzero
theorem unique_positive_anchor (F : ℝ → ℝ)
    (hm : StrictMonoOn F (Set.Ioi 0)) (f g : ℝ)
    (hf : 0<f) (hg : 0<g) (hF : F f=0) (hG : F g=0) : f=g := by
  apply hm.injOn hf hg
  rw [hF,hG]
def spectralFrequency (c mu L : ℝ) : ℝ := c*Real.sqrt mu/(2*Real.pi*L)
theorem spectral_scale (c mu L lam : ℝ) (hL : 0<L) (hl : 0<lam) :
    spectralFrequency c mu (lam*L)=spectralFrequency c mu L/lam := by
  unfold spectralFrequency
  field_simp [ne_of_gt hL,ne_of_gt hl,Real.pi_ne_zero] <;> ring
theorem spectral_frequency_positive (c mu L : ℝ) (hc : 0<c) (hm : 0<mu)
    (hL : 0<L) : 0<spectralFrequency c mu L := by
  unfold spectralFrequency
  have hs := Real.sqrt_pos.2 hm
  have hp := Real.pi_pos
  positivity
#print axioms upper_ratio_invariant
#print axioms lower_ratio_invariant
#print axioms coherence_ratio_invariant
#print axioms dilation_transitive
#print axioms invariant_constant
#print axioms no_absolute_scale_from_invariance
#print axioms unique_positive_anchor
#print axioms spectral_scale
#print axioms spectral_frequency_positive
end QCAL.ScaleInvarianceAndSpectralSelection
