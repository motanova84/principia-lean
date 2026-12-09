import Mathlib
/-! Autor: José Manuel Mota Burruezo. Reconstrucción parcial; no compilada. -/
noncomputable section
namespace QCAL.SynthesisArchive
open Filter Topology
theorem conditional_decay (m : ℝ → ℝ) (mass : ℝ)
    (h : Tendsto m atTop (𝓝 mass)) (hz : mass=0) :
    Tendsto m atTop (𝓝 0) := by simpa [hz] using h
#print axioms conditional_decay
end QCAL.SynthesisArchive
