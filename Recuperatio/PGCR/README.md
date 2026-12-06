# PGCR-QCAL — Mensura Coherentiae v1.0

Recovered from JMMB's protocol. Candidate Lean proof and exact rational Python instrument; not yet certified by Lean.

## Mathematical conventions

Lexicographically ordered edges (u,v), u<v, incidence +1 at u and -1 at v.
For K7, BB^T=7I-J; the cut projector is B^T B/7 and the cycle projector is I-B^T B/7. This is the graph cycle decomposition, not the harmonic cohomology of a complex with filled triangles.
For K6 incidence C, G=I+C^T C on 15 fundamental cycle coordinates.
E(v)=v^T G v=||v||²+||Cv||².
The rational seed is Psi=(N_audit/N_total)/(1+E(v)), for 0<=N_audit<=N_total and N_total>0.
The exponential three-factor protocol is a separate proposed functional, not identical to the rational seed. Its scalar defect requires a specified lift or zero/nonzero indicator. A finite field has no canonical ordered squared norm; the residue vector Cm mod 7 is retained instead.

## Limits

No canonical assignment of arbitrary dependency graphs to seven vertices is assumed.
A cut component is not automatically an inconsistency: an acyclic import graph can be valid.
The 15 defect coordinates and 21 edge flows must have explicit provenance.
Counting source keywords cannot establish successful proof checking.
Audit counts in input are claims until bound to verified Lean results and an exhaustive declaration inventory.
141.7001 Hz and 0.999999 are QCAL parameters, not measured physical properties of documents.
The SHA-256 digest binds data, not truth. The manifest covers selected source/configuration types, not every repository byte.
Zero edge flow gives undefined normalized closure, represented by null.

## Invocation

python3 Recuperatio/PGCR/qcal_coherence_sensor.py . --input evidence.json

Input keys: edge_flow (21 rationals), defect (15 rationals), discriminant_coordinates (15 integers), total_declarations (unique nonempty declaration names), audited_declarations (unique subset), provenance (description).
Use integers or rational strings, not floats.
The output contains the Hodge components' energies, residue vector, exact conditional rational coherence, source manifest and report digest.

No successful compilation or actual corpus-wide score is asserted by this registration.

## Persistent publication reference

DOI supplied by José Manuel Mota Burruezo: [10.5281/zenodo.24908393](https://doi.org/10.5281/zenodo.24908393). The deposit metadata and version have not been independently checked here. This reference does not certify the formal proofs.
