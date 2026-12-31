# Prescribing Contracting Barycenters on Metric Sums

Ryo Fukano · 040 · 0.1.0-rc1 · GitHub preprint

[PDF](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Lean proofs](../../lean/AutonomousMath/ProductBarycenters/) · [Finite checks](../../computational/040-product-barycenters/) · [日本語](../../research_notes/040-product-barycenters/) · [Citation](CITATION.cff) · [File hashes](SHA256SUMS)

## Which points can serve as the barycenter of one measure?

Fix a measure $\mu$. Any contracting barycenter must assign it a point $b$ satisfying
$$
 d(b,z)\le\int d(u,z)\,d\mu(u)
$$
for every $z$, by comparison with the point mass at $z$. On an $\ell^1$ sum of injective metric spaces these tests suffice, even when the sum itself is not injective. One can choose a contracting barycenter on all Radon probability measures of finite first moment that takes this one prescribed value.

If at least two factors have more than one point, all contracting barycenters act coordinate by coordinate exactly when no factor admits a measure and a point at which these inequalities hold with a common positive margin. For complete real trees the obstruction is branching. A pair of examples shows what a positive margin permits and why even two prescriptions need not be jointly possible.

An equivalent test for each injective factor uses distances alone. For every finite subset and every $\varepsilon>0$, a pair $x,y$ must exist with $d(x,z)+d(z,y)<d(x,y)+\varepsilon$ for every point $z$ of that subset. For a compact factor this amounts to asking whether the whole space is one metric interval. This interval may contain several geodesics between its endpoints.

## Verification

Lean checks prescription on finite sums of nontrivial hyperconvex factors for finitely supported laws with real weights. Its splitting criterion treats a given decomposition into two nonempty groups of factors. The passage to individual coordinates is in the paper. The [two-point comparison](../../lean/AutonomousMath/ProductBarycenters/ProductBarycenters/Two.lean) needs neither injectivity nor a transport duality assumption. The paper treats arbitrary index sets and general Radon laws. It also proves the equivalence on a compact injective space between the endpoint condition and the existence of a probability measure with constant distance potential. The finite checks evaluate the two examples using exact arithmetic.

OpenAI Codex developed the proof, manuscript, Lean sources and checks under human direction. There is no record of human verification or peer review. The comparison with earlier work does not establish priority.
