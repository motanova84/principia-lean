# LIBER II — UNIVERSALITAS
*De septem ad infinitum.*

Author: José Manuel Mota Burruezo · ORCID 0009-0002-1923-0773.

The published Liber I is preserved. This directory develops the universal complete-graph theory, separating mathematical proofs, Lean candidates, and computational tests.

## Roadmap

| Module | Scope | Initial status |
|---|---|---|
| UniversalIncidence | Explicit incidence, cycle basis, rank | Pending formal proof |
| UniversalGramian | Projector, inverse, determinant, spectrum | Existing conditional algebra; general incidence bridge pending |
| UniversalDiscriminant | Integral quotient and pairing for all n | Mathematical proof to register |
| UniversalFourier | Finite character orthogonality and unitary transform | Pending general formalization |
| UniversalFocalRigidity | Primitive focal vector and uniqueness of K7 | Pending formalization |
| EulerResolvent | Fixed-vector resolvent and Euler factors | Conditional identity; geometric selection pending |
| RiemannSpectralObstruction | Cancellation of symmetric ratio; counterexample | Candidate formalization |

Every claim must identify its hypotheses, proof, source revision and verification status. No assertion of RH, physical derivation of 141.7001 Hz, or global adelic realization is made.

Existing sources: [RelatioProjector](../archive/Rigiditatis/revision1/RelatioProjector.lean), [SylvesterDeterminant](../Recuperatio/SylvesterDeterminant.lean).

Lean 4.19.0 / Mathlib v4.19.0. Use lake env lean for standalone candidates; a successful default lake build does not verify this directory.
