# Asymptotic Dimension and Colorings of Shift Graphs

Ryo Fukano · 028 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/ShiftGraphs/) · [Finite tests](../../computational/028-shift-graphs/) · [日本語](../../research_notes/028-shift-graphs/)

Slide a window of $n$ symbols along a walk in a finite digraph. Windows related by a slide are adjacent in an undirected graph. At scale $r$, we want every chain of points of one color, with jumps of length at most $r$, to have bounded diameter in the original graph.

**Theorem 1.1** estimates the smallest palette at one scale. For each $j$ from 1 through $r$, properly color the graph $D_j$ joining distinct symbols connected by a directed walk of exactly $j$ steps. Subtract $n/j$ from the iterated logarithm of that chromatic number. The largest positive part estimates the iterated logarithm of the required palette up to an additive constant depending only on $r$.

**Theorem 1.2** classifies families with growing windows. A finite palette at each scale, even one whose size depends on the scale, implies that two colors suffice at every scale. The criterion is $\log^*\chi(D_j)=o(n)$ for each fixed $j$. The first scale at which bounded palettes fail can be any positive integer.

[019](../019-dimension-growth/) uses word spaces to separate two dimension functions. Here the exact lengths of walks on the alphabet determine the dimension of the entire family.

The Lean proofs cover both theorems, including the $3274r$ bound for sufficiently long windows at each fixed scale. The paper also gives a connected locally finite graph with Property A and no finite coloring by uniformly bounded connected components. This last construction and the local theorem for balls have written proofs.

Run `python3 verify.py 028 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
