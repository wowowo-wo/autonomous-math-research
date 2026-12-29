# Ball Intersections and Three-Dimensional Flats

Ryo Fukano · 036 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/FourBalls/) · [Finite checks](../../computational/036-four-balls/) · [日本語](../../research_notes/036-four-balls/)

## What happens when a fourth ball is added?

Write $D_m$ for the worst infimum of the common enlargement needed for at most $m$ balls with pairwise compatible radii. Let $E_4$ use only equal radii. Then
$$E_4\le D_4\le E_4+\tfrac{21}{2}D_3.$$

When $D_3$ is finite, $D_4$ is infinite exactly when an asymptotic cone contains an isometric copy of $\ell_1^3$ where the four even corners of each axis-parallel cube of side $s$ have ambient radius $3s/2$. The same four points can have radius $s$ if additional centers are available. The proof constructs the flat with four supporting functions that control all centers in the cone. For any prescribed sequence of diverging scales a single choice of basepoints works for every nonprincipal ultrafilter.

## Verification

Lean proves the comparison, the cone characterization, the prescribed-scale construction, the upper bound $3/2$ for the Lipschitz retraction and the dichotomy $1/2$ or $3/4$ for the asymptotic four-point Jung constant. The proof of optimality of the retraction bound and the application to graphs are in the paper. The computations include a finite grid whose ambient radius changes when one center is added.

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
