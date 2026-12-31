# Optimal Metric Estimates with Isometric Matchings

Ryo Fukano · 041 · 0.1.0-rc1 · GitHub preprint

[PDF](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Lean proofs](../../lean/AutonomousMath/OrbitRadius/) · [Finite checks](../../computational/041-isometric-matchings/) · [日本語](../../research_notes/041-isometric-matchings/) · [Citation](CITATION.cff) · [File hashes](SHA256SUMS)

## Can a best estimate preserve every matching in a given reconstruction?

Take several labeled copies of one finite metric space. Between each pair of copies we know that an isometry matches their points within a given distance. The isometry is unknown and can depend on the pair. How well can one estimate all distances at once? We measure the largest absolute error over labeled pairs and over **all** realizations of the observations.

Allowing an arbitrary metric and requiring an estimate compatible with the observations can give different answers. For two copies of a pair of points at distance 4, with matching bound 1, the least possible errors are $5/2$ and 4 respectively. We also find the least error when every distance between copies must be at least the matching bound for those copies. One nonexpansive projection takes any realization to an optimal one while preserving all its short matches. A straight-line deformation takes the space of realizations and every nonempty error sublevel to a common subset of the optimal realizations.

## What can the set of optimal realizations look like?

Even for two copies it can have the homotopy type of a sphere of any nonnegative dimension. The key is to determine which isometries can all be short matches of the same optimal realization. At matching bound $t$, a finite nonempty family of isometries can coexist exactly when their images of every point have diameter at most $2t$. This determines the nerve of a convex cover. The nerve is the Vietoris–Rips complex of the full isometry group in the maximum displacement metric, using a closed threshold.

Every finite group with a bi-invariant metric occurs isometrically as such a displacement group. An approximation result of Niemiec already allows one to recover a chosen threshold graph. The construction here preserves all displacement distances exactly.

## Verification

[Lean](../../lean/AutonomousMath/OrbitRadius/) checks the three error thresholds, the projection, the segment estimates giving joint continuity, the simultaneous matching test, and the displacement construction for nontrivial finite groups. For every nonnegative dimension it verifies the sphere face pattern at matching bound $1/2$ and the strict increase in optimal error from $5/4$ to $2$. The paper supplies the singleton case, the topological argument and the calculation over the full interval of scales. The theorem assumes an isometry for each pair of copies. A Hausdorff bound alone need not provide one.

The [finite computations](../../computational/041-isometric-matchings/) separately test 1,425 inputs, counting repetitions, and six metric group examples. OpenAI Codex developed the proofs, manuscript, Lean code and tests under human direction. Human verification, peer review and priority are unconfirmed.
