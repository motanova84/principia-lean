# Registrum Lean — Ergodica Universalis II.090–094

JMMB · QCAL ∞³. Remote tree verified at f01e921223b30cebd1d57de643faa72345bacad3. Source preservation precedes compilation.

| Gradus | Source | Commit | Git blob |
|---|---|---|---|
| 090 | [Gradus090ErgodicIntegral.lean](../Gradus090ErgodicIntegral.lean) | 6eed77e19b06d71aafb323737973809f5bd46126 | 24ac09a35c9d304e4745adc08d77d434516c6136 |
| 091 | [Gradus091FiniteErgodic.lean](../Gradus091FiniteErgodic.lean) | 1b540e461e0c99ab0b7e202e4676cc18a919eba1 | 5c21ee59c7012397e3b4b18beaa4928f5bfd0e00 |
| 092 | [Gradus092InfiniteErgodic.lean](../Gradus092InfiniteErgodic.lean) | 3390e9b7101c6164baedf6abc307633631bc978c | 80dad243e9b0a80aefa2ccb28a787587157e9e6f |
| 093 | [Gradus093IntegralSeries.lean](../Gradus093IntegralSeries.lean) | 6fadb0b9ef60291ff75689dbd48affdd363ca4bf | afc7e6e0347194e6e997d9a678f825aeaccaf665 |
| 094 | [Gradus094ErgodicSynthesis.lean](../Gradus094ErgodicSynthesis.lean) | f01e921223b30cebd1d57de643faa72345bacad3 | 8336c51277d7dc9cfaf41e2fc53b23d57c6323fd |

## Scope
- 090 retains supplied proof bodies with shortened header; previous Gradus090Ergodic.lean is preserved.
- 091–094 are reconstructed candidates, not verbatim archival copies.
- 091 uses the modal limit as an explicit premise.
- 092 uses summable nonnegative weights, a uniform scalar bound and modal limits. The specialization to lp state weights and scalar integral requires discharge of these hypotheses.
- 093 uses weighted cosine series and proposes the integration interchange API; check elaboration and prove the lp inner-product bridge.
- 094 composes explicit integral and limit hypotheses, not a fully discharged dependency graph.
- T=0: the integral average is totalized to zero in Lean, unlike the continuous sinc extension; use T>0 for comparisons.
- No compilation or axiom certification performed. Git blob IDs are not SHA-256 digests. Literal source preservation and full corpus manifest remain open.
- No proof of RH or global NS3D follows from the conditional arithmetic and energy statements. Geometry-to-spectrum realization remains open.

All six analytic Markdown files in this directory were also verified in the remote tree. Earlier records remain unchanged.
