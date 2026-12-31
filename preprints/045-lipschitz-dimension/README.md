# A sharp covering threshold for Lipschitz dimension and surfaces with Euclidean tangents

Ryo Fukano · Version 0.1.0-rc1 · GitHub preprint · 1 January 2027

[Paper](paper.pdf) · [TeX and bibliography](paper.tex) · [Japanese guide](../../research_notes/045-lipschitz-dimension/) · [Citation](CITATION.cff) · [Checksums](SHA256SUMS)

For geodesic spaces the threshold is $t\log t$. Below it, every distance function is Lipschitz light with uniform control. At the threshold, a compact example has infinite Lipschitz dimension even on every nonempty open subset. The paper also constructs surfaces with Euclidean measured tangents.

## Partial Lean formalization

Lean verifies Theorem 1.1, the local obstruction and Hausdorff dimension in a coordinate construction for Theorem 1.2, and a strengthened form of Proposition 4.2 in that construction. The measured convergence argument for Theorem 1.3 depends on geometric hypotheses.

| Passage | Verification boundary |
| --- | --- |
| Theorem 1.1 | [Radial theorem](../../lean/AutonomousMath/Light/Light/RadialTheorem.lean) and [sharpness](../../lean/AutonomousMath/Light/Light/SharpExample.lean) |
| Theorem 1.2 | [A compact geodesic space](../../lean/AutonomousMath/Light/Light/TwinMain.lean) with Hausdorff dimension one and infinite Lipschitz dimension on every nonempty open subset. The matching covering upper bound on this example, the Nagata and Assouad dimensions, all source tangents and the surface fillings remain outside Lean. |
| Proposition 4.2 | [Fixed centers](../../lean/AutonomousMath/Light/Light/TwinConclusion.lean) can be chosen at a dense set of domain points. The [comparison of the two constructions](../../lean/AutonomousMath/Light/coordinate-graphs.md) and the [Cantor set consequence](../../lean/AutonomousMath/Light/pointed-midpoints.md) are paper arguments. |
| Theorem 1.3 | [Measured convergence](../../lean/AutonomousMath/Light/Light/MeasuredDisks.lean) on the compact surface given metric, area, regularity and smoothing data. The full geometric realization, punctured plane and sequence-space embeddings remain outside Lean. |

The other claims in the paper should be read as mathematical arguments unless explicitly covered by the [declaration guide](../../lean/AutonomousMath/Light/). The [isolated build](../../lean/AutonomousMath/Light/lean-check.log) covers 138 modules, 827 theorem constants and 388 named axiom reports. The [integer checks](../../computational/045-lipschitz-dimension/) test finite cases only.

Follow [Mathlib setup](../../REPRODUCING.md#mathlib) for Light, then run `python3 verify.py 045` at the repository root. OpenAI Codex conducted the research, writing and formalization under human direction. No human verification or peer review is claimed. See [disclosure](../../AI_DISCLOSURE.md) and [licenses](../../LICENSE.md).
