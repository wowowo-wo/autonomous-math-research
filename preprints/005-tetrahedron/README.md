# A two-vertex quasigeodesic that misses part of the joining edge

Version 0.1.0 · [10.5281/zenodo.25698290](https://doi.org/10.5281/zenodo.25698290)

All versions · [10.5281/zenodo.25698289](https://doi.org/10.5281/zenodo.25698289)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Japanese notes](../../research_notes/005-tetrahedron/) · [Checks](../../computational/005-tetrahedron/check.py)

Ryo Fukano · Prove2Me account [ryo](https://prove2.me/submissions/ac5bdedb-fe9c-432f-96f8-e1379e3ea58f) · Result 005

On a regular tetrahedron, a simple closed polygonal curve passes through exactly two vertices $A$ and $B$. The curve satisfies the two-sided angle inequalities in the formalization, yet misses $(0,3,3)$, a point one quarter of the way from $A=(0,0,0)$ to $B=(0,12,12)$. This refutes the formal assertion that the entire segment $AB$ lies on every such curve.

The question comes from [O’Rourke and Vîlcu, Open Problem 1](https://doi.org/10.3390/info13050238). The Lean statement specifies a triangulation and a coloring of the two sides. The proof checks this concrete witness. The paper gives a geometric proof and a separate corollary on arbitrarily many crossings and persistence under perturbation. Only the explicit example is formalized.

[Formal problem](https://prove2.me/theorems/88853e9f-f035-596d-ab1c-dabd434f7902) · [Accepted submission](https://prove2.me/submissions/ac5bdedb-fe9c-432f-96f8-e1379e3ea58f) · [Lean source](../../lean/AutonomousMath/Tetrahedron/Submitted/Tetrahedron.lean) · [Submitted explanation](explanation.md) · [Citation](CITATION.cff)

Prove2Me recorded submission at 2026-12-27T12:46:11.446013+00:00 and acceptance at 2026-12-27T12:49:01.282758+00:00 (UTC). The [archive](../../lean/AutonomousMath/Tetrahedron/) gives hashes, dependencies and reproduction instructions. See the [AI disclosure](../../AI_DISCLOSURE.md).
