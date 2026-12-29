# Tropical Rank of Entrywise Sums and Injective Hulls of Metric Products

Ryo Fukano · 033 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/SumRank/) · [Finite checks](../../computational/033-tropical-rank/) · [日本語](../../research_notes/033-tropical-rank/)

The tropical rank of a real matrix is the largest size of a square submatrix with a unique maximizing assignment. We add two matrices by ordinary addition in every entry.

**Theorem 1.1.** A bound on each of the two ranks gives a bound on the rank of the sum, independent of the matrix size. Exponential growth is necessary. For every positive integer $m$, a matrix $A$ of order $2^m$ with entries in $\{0,-1\}$ can have rank at most $\lfloor(2+\sqrt2)m+1/2\rfloor$ while $A+A^{\mathsf T}$ has full rank.

**Theorem 1.2.** For unbounded spaces $X,Y$, the injective hull of the sum product has finite asymptotic rank if and only if both products obtained by replacing a factor with the real line have hulls of finite asymptotic rank. The same holds for combinatorial dimension. The infimal error of the two-list test over all lengths adds under sum products and takes the maximum under maximum products.

**Theorem 1.3.** If every exchange of two columns loses more than $B\ge0$ on the diagonal of a sufficiently large square matrix, some prescribed-size submatrix has a gap greater than $(1-\eta)B$ between its two best assignments. Here $0<\eta<1$. Its rows and columns may be chosen separately.

Lean covers these matrix bounds and the permutation criteria for the geometric results, including a proper unbounded example. The paper uses [Jørgensen and Lang](https://arxiv.org/abs/2206.08153v3) to interpret those criteria. See the [formal statements](../../lean/CONTENTS.md#033--tropical-rank-of-entrywise-sums-and-injective-hulls-of-metric-products).

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
