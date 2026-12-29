# Adaptive Reconstruction of Finite Metrics

Ryo Fukano · 029 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/Recover/) · [Finite tests](../../computational/029-adaptive-reconstruction/) · [日本語](../../research_notes/029-adaptive-reconstruction/)

You may ask for the distance between any two of $n$ labels. How many questions does it take to recover all distances, including a set of answers that proves the reconstruction is unique among all metrics?

Two minima matter. Let $s$ count the fewest distances that determine the metric and $k$ the fewest edges in a weighted graph realizing it. The graph may contain unobserved vertices. For an equilateral space, a star uses just $n$ edges but every pair of labels has to be measured. On a line, consecutive distances and the distance between the extremes suffice.

**Theorem 1.2.** One randomized procedure always reconstructs the input and certifies it, with expected cost $O(\min\{n^2,\sqrt{nks}\})$ on each input. It receives neither parameter. The cost counts exact distance queries and allows unrestricted computation between them.

**Theorem 1.3.** Fix budgets $256n\le K\le S\le n^2$. The worst-case expected cost for $k\le K$ and $s\le S$ has the same order with $K,S$ in place of $k,s$. The lower bound holds even on a known finite family of diameter-one metrics with six possible positive distances, for estimates with maximum error strictly below $1/12$ and success probability at least $2/3$ on each input.

**Proposition 2.2.** A distance is necessary in every certificate precisely when it lacks either a sum witness or a difference witness through a third label. The necessary pairs form the unique minimum certificate.

The [formal proofs](../../lean/AutonomousMath/Recover/) cover all three statements for query trees with finite random choices at each node. The text also treats arbitrary random tapes, high-probability bounds and simultaneous lower and upper restrictions on both minima.

Run `python3 verify.py 029 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
