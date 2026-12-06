# principia-lean

Principia Geometriae Relationis — Corpus Formalis. This repository is a Lean 4
and Mathlib project for formal mathematical foundations and traceable proofs.

## Current formalization scope

`Principia.Relatio.GradusI` currently defines the vertex, edge, and triangle
counts for the seven-vertex complete graph using binomial coefficients, and
proves that they are 7, 21, and 35. These are foundational combinatorial
identities only; they do not claim to formalize the original Gradus I chapter,
the incidence/cycle identities, or any physical or empirical QCAL claims.
The original manuscript and its precise definitions are needed to establish
unambiguous chapter-to-theorem correspondence before extending the formalization.

`Auditio.lean` prints the axioms used by each of the current theorems. The
Lean build in CI compiles both libraries, including this audit.

## Reproducibility

Lean is pinned by `lean-toolchain`, Mathlib by the immutable revision in
`lakefile.toml`, and transitive dependencies by `lake-manifest.json`.

Run the project checks with:

```sh
lake build
```
