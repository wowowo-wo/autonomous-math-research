# Growth and uniqueness of visual boundaries of injective metric spaces

Ryo Fukano · Version 0.1.0-rc1 · GitHub preprint · 2 January 2027

[Paper](paper.pdf) · [TeX and bibliography](paper.tex) · [Japanese guide](../../research_notes/046-straight-tracking/) · [Citation](CITATION.cff) · [Checksums](SHA256SUMS)

Fix a metric space and choose geodesics in two different ways. Can the visual boundary change? For consistent conical bicombings on an injective space, the answer depends on how many separated points fit in a ball.

Let $P(R)$ denote the packing number at scale one in the ball of radius $R$ about a fixed point. If $\log P(R)=O(R^\alpha)$ for some $\alpha<1/2$, the identity extends to a homeomorphism of the two visual closures. A proper injective example with $\log P(R)$ of order $\sqrt R$ admits a one-point boundary and another boundary containing a Hilbert cube.

## The three main theorems

Lean checks versions of Theorems 1.1–1.3. It uses hyperconvexity for injectivity, finite separated sets for packing numbers and based paths for the visual closure. The third theorem uses radial path families and allows the geometric condition on either side of a rough isometry.

| Theorem | Conclusion | Lean declaration |
| --- | --- | --- |
| 1.1 | The identity extends uniquely to a uniform homeomorphism for arbitrary basepoints. | [`Bic.Rank.growth_closure`](../../lean/AutonomousMath/Bic/Bic/Identity.lean#L62) |
| 1.2 | The same proper injective space realizes the critical growth and the two different boundaries. | [`Bic.critical_visual_boundaries`](../../lean/AutonomousMath/Bic/Bic/VisualMetric.lean#L42) |
| 1.3 | The induced boundary map preserves asymptotic distance. The extension is continuous at every boundary point, even if the original map is discontinuous. | [`Bic.Rank.boundary_invariance`](../../lean/AutonomousMath/Bic/Bic/Invariance.lean#L23) |

See the [formal scope](../../lean/AutonomousMath/Bic/) and [kernel and axiom report](../../lean/AutonomousMath/Bic/lean-check.log). Arguments outside that scope are paper proofs. The [finite checks](../../computational/046-straight-tracking/) illustrate specific steps.

Follow the [Mathlib instructions](../../REPRODUCING.md#mathlib) for Bic and run `python3 verify.py 046` at the repository root. OpenAI Codex conducted the research, writing and formalization under human direction. No human verification or peer review is claimed. See [disclosure](../../AI_DISCLOSURE.md) and [licenses](../../LICENSE.md).
