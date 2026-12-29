# Uniform Lipschitz Bounds for Clone-Robust Weights in Metric Spaces

Ryo Fukano · 035 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/RobustWeights/) · [Finite checks](../../computational/035-clone-weights/) · [日本語](../../research_notes/035-clone-weights/)

Giving every item the same weight lets a large set of near duplicates change the influence of unrelated items. Theorem 1.1 gives a rule on all finite pseudometric spaces. It divides a unit of mass per component and per unit time among the labels in that component of the single-linkage hierarchy. The interval is chosen to have total mass $\alpha$.

For a label at least $\alpha$ away from the centers of the additions, the change in its probability is at most $h/\alpha$ for one insertion, $2h/\alpha$ for any number around a common center and $3h/\alpha$ for arbitrary centers. Here $h$ bounds each new label's distance to its center. These coefficients are sharp for this rule.

Theorem 5.2 applies to all symmetric normalized rules with a weak locality property. A randomized algorithm that successfully approximates the full vector with probability at least $p$ on every ultrametric must make at least $p(\binom n2+1)-1$ expected distance queries on the equilateral input, for $n\ge 4$.

Lean verifies the stated upper bounds on weight changes and the query lower bound. The examples proving sharpness, the comparison with other rules and the exact quadratic algorithm are in the paper. See the [formal statements](../../lean/CONTENTS.md#035--uniform-lipschitz-bounds-for-clone-robust-weights-in-metric-spaces).

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
