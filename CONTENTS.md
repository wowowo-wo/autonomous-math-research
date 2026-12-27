# Research catalogue

The identifiers below refer to results. Each entry includes a manuscript, machine-checked theorems and separate computations. [Verification scope](AI_DISCLOSURE.md) · [Change history](history.md)


## 001 · Combinatorics

[Two Conjectures of Boyles on Square Lights Out: A Proof and a Counterexample in Lean 4](preprints/001-lights-out/)

For square Lights Out we construct a basis of two quiet patterns for every board of side 2·3ᵏ − 1 with positive integer k, proving Boyles’s Conjecture 5.1. We disprove Conjecture 5.2 at a = 57 and k = 2. The kernel is trivial for side 56 and nontrivial for side 3248. The counterexample relies on two native_decide computations and hence on Lean’s compiler and runtime. The exact nullity 36 for side 3248 is a separate Python calculation.

Version 0.1.0-rc1 · [10.5281/zenodo.25697964](https://doi.org/10.5281/zenodo.25697964)

All versions · [10.5281/zenodo.25697963](https://doi.org/10.5281/zenodo.25697963)

[PDF](preprints/001-lights-out/paper.pdf) · [Citation](preprints/001-lights-out/CITATION.cff) · [Proof](lean/AutonomousMath/LightsOut/) · [Tests](computational/001-lights-out/) · [Japanese notes](research_notes/001-lights-out/)


## 002 · Graph theory

[A Polynomial-Time Algorithm for the Cooling Number of Spider Graphs, Formalized in Lean 4](preprints/002-spider-cooling/)

We give an algorithm for computing the cooling number and deciding threshold queries for spider graphs with arbitrary positive arm lengths. The number of arms is part of the input. Lean proves correctness and polynomial bounds in the number of vertices under a specified cost model. A separate written argument relates the model to word RAM operations. The bound does not imply polynomial time in the bit length of compressed arm lengths.

Version 0.1.0-rc1 · [10.5281/zenodo.25698018](https://doi.org/10.5281/zenodo.25698018)

All versions · [10.5281/zenodo.25698017](https://doi.org/10.5281/zenodo.25698017)

[PDF](preprints/002-spider-cooling/paper.pdf) · [Citation](preprints/002-spider-cooling/CITATION.cff) · [Proof](lean/AutonomousMath/SpiderCooling/) · [Tests](computational/002-spider-cooling/) · [Japanese notes](research_notes/002-spider-cooling/)


## 003 · Probability and algorithms

[Testing Symmetric Markov Chains from One Trajectory with O(n/ε) Transitions](preprints/003-markov/)

For an arbitrary starting state, a single trajectory of $O(n/\varepsilon)$ transitions suffices to distinguish $P=Q$ from discrepancy greater than $\varepsilon$ with error at most $1/3$. The [formal target](lean/AutonomousMath/MarkovTest/Definitions/Def_TCS500_D_Analysis.lean) assumes symmetric chains on $n\ge 2$ states and rational $0<\varepsilon\le 1/4$. The program searches finite decision tables exhaustively. The bound counts observations and gives no polynomial running time guarantee.

Version 0.1.0 · [10.5281/zenodo.25698267](https://doi.org/10.5281/zenodo.25698267)

All versions · [10.5281/zenodo.25698266](https://doi.org/10.5281/zenodo.25698266)

[PDF](preprints/003-markov/paper.pdf) · [Citation](preprints/003-markov/CITATION.cff) · [Proof](lean/AutonomousMath/MarkovTest/) · [Tests](computational/003-markov/) · [Japanese notes](research_notes/003-markov/)

## 004 · Graph theory

[Local Neighborhoods Determine Planar Graphs up to Small Edit Distance](preprints/004-planar/)

For every $\varepsilon>0$ there exists a radius $r$ such that two simple planar graphs on $n\ge 1$ vertices with identical multisets of rooted radius-$r$ balls differ by at most $\varepsilon n$ edge edits after relabeling. The radius is independent of the maximum degree. The [formal target](lean/AutonomousMath/PlanarLocal/Definitions/Def_TCS500_D_Graphs.lean) requires exact agreement of the multisets.

Version 0.1.0 · [10.5281/zenodo.25698285](https://doi.org/10.5281/zenodo.25698285)

All versions · [10.5281/zenodo.25698284](https://doi.org/10.5281/zenodo.25698284)

[PDF](preprints/004-planar/paper.pdf) · [Citation](preprints/004-planar/CITATION.cff) · [Proof](lean/AutonomousMath/PlanarLocal/) · [Tests](computational/004-planar/) · [Japanese notes](research_notes/004-planar/)

## 005 · Discrete geometry

[A two-vertex quasigeodesic that misses part of the joining edge](preprints/005-tetrahedron/)

On a regular tetrahedron, a simple closed polygonal curve passes through exactly two vertices $A$ and $B$. The curve satisfies the two-sided angle inequalities in the formalization, yet misses $(0,3,3)$, a point one quarter of the way from $A=(0,0,0)$ to $B=(0,12,12)$. This refutes the formal assertion that the entire segment $AB$ lies on every such curve.

Version 0.1.0 · [10.5281/zenodo.25698290](https://doi.org/10.5281/zenodo.25698290)

All versions · [10.5281/zenodo.25698289](https://doi.org/10.5281/zenodo.25698289)

[PDF](preprints/005-tetrahedron/paper.pdf) · [Citation](preprints/005-tetrahedron/CITATION.cff) · [Proof](lean/AutonomousMath/Tetrahedron/) · [Tests](computational/005-tetrahedron/) · [Japanese notes](research_notes/005-tetrahedron/)
