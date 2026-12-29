# Injective Hulls of Subdivided Grids with Flat Asymptotic Cones

Ryo Fukano · 037 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/PlanarHull/) · [Finite checks](../../computational/037-grid-hulls/) · [日本語](../../research_notes/037-grid-hulls/)

## A planar graph and its injective hull

Start with the square grid and subdivide some vertical edges once. The extra distance between original vertices can be kept below $1+\omega(d_1)$ for any prescribed nondecreasing unbounded sublinear function $\omega$. Every asymptotic cone is isometric to the maximum-norm plane.

The injective hull contains every finite metric space isometrically. One cone of the hull contains every separable metric space. Even with centers restricted to the graph, the unit sphere in another cone contains a continuum of points at pairwise distance two.

## The order of the operations

For the same graph centers $p_n$, the injective hull of the radius-$n$ ball, scaled by $1/n$, converges to a square. Its Gromov–Hausdorff distance from the equally scaled radius-$n$ ball in the full hull tends to one, the largest possible limit for two spaces of diameter at most two.

## Verification

Lean checks the unit graph construction, the plane and universality statements, the equilateral family and both limits. The paper also identifies the whole graph plane with the constant functions inside a larger space of monotone functions. That construction, the dimension argument and the result on prescribed observation radii are proved in the text.

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
