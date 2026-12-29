# Signed Word Equations and Attainment of Fractional Graph Ranks at Four

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 018 · 0.1.0-rc1

[Paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/018-rank-four/)

A single graph with 274 vertices and independence number four has normalized rank $4+1/d$ at every block size $d\ge1$. This holds over each field of characteristic different from two, even after minimizing over all fields, and for real and complex orthogonal representations of the complement. The infimum is four and no finite size attains it.

[Ganz, §16](https://hexagonmath.org/2612.09426v1) asks about inverse-linear excess along an infinite sequence. For fitting matrices, [Ganz, Theorem 12.2](https://hexagonmath.org/2612.06222v1) supplies bounded unnormalized excess. Here it is exactly one in all the indicated models and at every positive size.

## Formal verification

Lean proves Theorem 1.1, including the independence number. It also verifies how signed word equations determine costs, why odd exterior powers restrict the common attaining sizes, and how every allowed monoid occurs. For example, attainment at six forces attainment at twenty in this construction. [017](../017-multicoloring/) gives a 5-regular conflict graph where this implication fails.

The linear order bound, effective undecidability reduction, connected geometric construction and the infinite-family maximum formula are proved in prose. The formal degree-five construction uses closed cycles of incidences.

[Proof guide](../../lean/AutonomousMath/RankFour/) · [Build and kernel replay log](../../lean/AutonomousMath/RankFour/lean-check.log) · [Independent checks](../../computational/018-rank-four/)

OpenAI Codex conducted the research, prepared the manuscript and wrote the proofs and tests under Ryo Fukano's direction. Human verification and peer review are pending. The formal checks establish the Lean statements. They do not establish priority. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Cite [this version](CITATION.cff) with its Git revision. This GitHub preprint has no DOI. The [manifest](SHA256SUMS) covers the paper, proofs, computations and notes.
