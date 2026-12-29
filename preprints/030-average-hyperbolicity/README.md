# A Sharp Square Root Bound for Average Hyperbolicity

Ryo Fukano · 030 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/MeanTree/) · [Finite checks](../../computational/030-average-hyperbolicity/) · [日本語](../../research_notes/030-average-hyperbolicity/)

In a rooted tree, the similarity of two leaves is the length shared by their paths from the root. For any three leaves the smallest two similarities agree. How much must a bounded symmetric table change, on average, to obey this rule?

For independent samples $X,Y,Z$ put

$$
H=\mathbb E\bigl(\min\{s(X,Z),s(Y,Z)\}-s(X,Y)\bigr)_+.
$$

**Theorems 1.1 and 1.2.** For $0\le s\le b$, the infimum of the mean absolute error over compatible rooted trees is at most $198\sqrt{bH}$. This gives the square root estimate asked for in [Yim, Section 5](https://arxiv.org/abs/2609.18023v3). The exponent is optimal. The measurable version assumes product measurability and a measurable diagonal.

The proof groups similar rows before fitting a hierarchy. With at most $2k$ groups, the mean error of the fitted table is at most $96b/(k+1)+102kH$. A tree with at most $4k$ internal vertices attains this bound up to any positive tolerance.

**Theorem 1.3.** For finite distances we obtain sharp exponents for approximation by ultrametrics and by tree pseudometrics. On a family built from four-cycles we compute both optimal errors exactly.

For the sum of errors over unordered pairs, we also give sharp linear bounds. The ultrametric fit costs at most the sum of the three-point gaps. For a prescribed root, the tree fit costs at most twice the sum of the corresponding rooted gaps. The earlier bounds of [Yim and Gilbert](https://proceedings.neurips.cc/paper_files/paper/2023/hash/16bce4070c4e23434451b180348e3814-Abstract-Conference.html) use factors four and eight and have a faster algorithmic guarantee.

Lean verifies the finite inequalities, the hierarchy encoded by nested sets and the sharpness examples. The graph realization, the extension to measurable spaces and the running time of the deterministic algorithm have written proofs. See the [formal statements](../../lean/CONTENTS.md#030--a-sharp-square-root-bound-for-average-hyperbolicity).

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
