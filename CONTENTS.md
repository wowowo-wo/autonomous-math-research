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
