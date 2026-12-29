# Single Linkage on Every Interval of an Ordered Metric Space

Ryo Fukano · 027 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/IntervalLink/) · [Constructions and tests](../../computational/027-interval-linkage/) · [日本語](../../research_notes/027-interval-linkage/)

A minimum spanning tree records every single linkage merger on one data set. Restricting the tree to a time interval can disconnect the observations. How many edges of the complete metric graph should we keep if the interval will be chosen later?

For exact merger times, all pairs can be necessary. Allowing a fixed delay factor $q>1$ reduces the optimal worst-case edge count to $\Theta_q(n\log n\log\log n)$ through $q=2$ and $\Theta_q(n\log n)$ for $q>2$. At factor two, each of the edges counted in the lower bound is indispensable even if every other edge is available.

**Theorem 6.1** gives a second way to use the lower bound. Over any field, for $b$ copies of the component spaces, each indispensable edge at factor $q$ requires at least $b$ relations in any presentation approximating them at interleaving factor $\sqrt q$. The presentation can introduce auxiliary generators. See also [020](../020-component-costs/).

The [Lean proofs](../../lean/AutonomousMath/IntervalLink/) include the finite bounds on both sides of the transition. The paper explains the graph and component-space interpretations and derives the asymptotic orders.

Run `python3 verify.py 027 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
