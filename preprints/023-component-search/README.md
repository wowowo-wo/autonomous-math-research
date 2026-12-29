# Derandomizing Component Search and Approximating Weighted Treedepth

Ryo Fukano · 023 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/HubLabels/) · [Checks](../../computational/023-component-search/) · [日本語](../../research_notes/023-component-search/)

A query at a vertex either finds the target or tells us which component contains it after the query vertex is deleted. The target itself must be queried. Costs can differ between vertices. A random order may make each target cheap on average even though every order in its support is expensive for some target.

* **Theorem 1.1.** There is one order with cost at most 200 times the expected cost at each target simultaneously. For explicitly listed distributions with rational data the construction takes deterministic polynomial time.
* **Theorem 1.2.** With $n^2$ calls to an $\alpha$-approximation for positive weighted sums, we obtain a $400(\alpha+1)$-approximation to weighted treedepth.
* **Corollary 1.3.** A randomized polynomial-time algorithm achieves $O(\sqrt{\log(2n)})$ with probability at least $2/3$. The proof uses the [balanced element cut algorithm of Kolmogorov and Spalding-Jamieson](https://arxiv.org/abs/2603.15782v2).

Lean proves the order comparison, the equivalence of two depth bounds, and the transfer for successful transcripts. See the [formal scope](../../lean/AutonomousMath/HubLabels/README.md) for the distinction between these statements and the algorithmic claims. The randomized separator algorithm is an external theorem.

Use `python3 verify.py 023 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
