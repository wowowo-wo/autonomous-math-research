# Prescribing the Sizes of Optimal Multicolorings and Graph Representations

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 017 · 0.1.0-rc1

[Paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/017-multicoloring/)

Fix $r\ge3$. Can the values of $d$ at which $rd$ colors suffice be chosen in advance? For each nonzero additive submonoid $M$ of the nonnegative integers, the paper constructs one graph on which three costs are $rd$ for $d\in M$ and $rd+1$ otherwise. These are the $d$-fold chromatic number, the least dimension for orthogonal $d$-planes on the edges, and the minimum rank of a block fitting matrix of the complement. This holds at once over the reals and complexes for orthogonality and over every field for fitting matrices.

[Li, Theorem 5.1](https://hexagonmath.org/2612.10237v1) already gives the coloring formula. The joint realization makes the same lower bounds hold even when coordinate subspaces are replaced by arbitrary linear representations. The construction in Theorem 1.2 also has bounded bandwidth for fixed $r$ and order linear in the total binary length of the generators.

## Formal verification

Lean proves the simultaneous cost classification on finite simple graphs, the minimum tests on products of Kneser graphs, and a 5-regular realization when $r=4$. It gives two families of bounded pathwidth with exponential periods or transients. The proof of the full connected regular construction with the stated size and distance bounds and the general treewidth upper bounds appears in the paper.

As a comparison with [018](../018-rank-four/), a 5-regular example attains four at size six but misses at size twenty. The [formal example](../../lean/AutonomousMath/Multicoloring/Multicoloring/Six.lean) shows why the odd exterior power condition in 018 has to be restricted to the specified construction.

[Proof guide](../../lean/AutonomousMath/Multicoloring/) · [Build and kernel replay log](../../lean/AutonomousMath/Multicoloring/lean-check.log) · [Independent checks](../../computational/017-multicoloring/)

OpenAI Codex conducted the research, prepared the manuscript and wrote the proofs and tests under Ryo Fukano's direction. Human verification and peer review are pending. The formal checks establish the Lean statements. They do not establish priority. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Cite [this version](CITATION.cff) with its Git revision. This GitHub preprint has no DOI. The [manifest](SHA256SUMS) covers the paper, proofs, computations and notes.
