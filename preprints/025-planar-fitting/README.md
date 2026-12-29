# Fitting Planar Distances with Bounded Additive Error

Ryo Fukano · 025 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/PlaneFit/) · [Algorithm and tests](../../computational/025-planar-fitting/) · [日本語](../../research_notes/025-planar-fitting/)

Given a distance reading for every pair of labels, place the labels in the Euclidean plane so as to minimize the largest absolute error. [Bădoiu, Demaine, Hajiaghayi and Indyk, §8](https://erikdemaine.org/papers/Embedding_DCG/paper.pdf#page=24) asked for a polynomial-time approximation from the distances alone.

**Theorem 1.1.** For complete symmetric nonnegative rational data with zero diagonal, a deterministic polynomial-time algorithm achieves at most $2\cdot 10^{28}$ times the minimum error. This includes exact realization when the minimum is zero. The table may violate the triangle inequality.

Four readings constrain the relative signs of two height differences. Lemma 3.1 bounds the discrepancy around every closed walk. It permits independent choices of orientation in disconnected parts of the comparison graph. Section 5 explains how to choose a tolerance from the readings. The very large constant is a worst-case bound.

Lean proves the geometric inequalities, exact criterion, threshold and approximation guarantee. The implementation of the graph algorithms and the bit complexity have written proofs. The [Python implementation](../../computational/025-planar-fitting/check.py) accepts rational tables on standard input with `--fit`.

Run `python3 verify.py 025 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
