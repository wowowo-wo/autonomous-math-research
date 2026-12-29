# Estimating Steiner Forest Costs from Minimum Spanning Trees

Ryo Fukano · 031 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/LevelTrees/) · [Finite checks](../../computational/031-steiner-forests/) · [日本語](../../research_notes/031-steiner-forests/)

A demand asks us to connect two given points. Different demands can use the same edges. Suppose we know the demand lengths. For every positive threshold we also know a minimum spanning tree on the endpoints of demands at least that long, including the names of its vertices and the lengths of its edges. How much can two optimal costs with these same observations differ?

**Theorem 1.1.** The worst ratio of positive optima on $n$ points is of order $\log n/\log\log n$. The lower bound holds even for a perfect matching with a unique minimum spanning tree at each threshold, for every sufficiently large even $n$.

In fact, let $p(n)$ be the least integer $p\ge 2$ with $p^p\ge n$. The upper estimate uses only the multisets of edge lengths at $p(n)$ thresholds. It lies between the optimum and $2p(n)+3$ times that value. The same method estimates the minimum length of a forest plus the sum of the largest vertex labels on its components, for arbitrary nonnegative labels.

**Theorem 1.2.** With distance queries and $k$ demands, a randomized algorithm estimates the optimum from above within a factor $2p(2k)+4$ in nearly linear time in $k$. It uses a different threshold for selecting endpoints and for capping distances. The [earlier estimate of Mahabadi and Tarnawski](https://arxiv.org/abs/2610.06053v1) had a logarithmic factor. The lower bound of Theorem 1.1 concerns the prescribed tree observations. Algorithms free to query other distances may do better.

Lean verifies the bounds from tree observations, the matching construction and the deterministic propagation of errors in the tree weights. The randomized MST algorithm, amplification and running time are outside the formalization. See the [formal statements](../../lean/CONTENTS.md#031--estimating-steiner-forest-costs-from-minimum-spanning-trees).

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
