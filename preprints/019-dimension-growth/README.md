# Colored and Uncolored Dimension Growth on Graphs of Maximum Degree Three

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 019 · 0.1.0-rc1

[Paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/019-dimension-growth/)

A cover can keep the number of sets near each point small. A coloring must also keep every chain of nearby points of one color within a bounded region. How much must the radius increase to pass from the first condition to the second?

For multiplicity $N$, the least universal factor is $\lceil N/2\rceil$. If every closed ball of that larger radius lies in a member of the cover, $N$ colors suffice with no increase in the diameter bound. Below the threshold even increasing the palette and the allowed diameter to arbitrary fixed finite bounds can fail. The [finite obstruction](../../lean/AutonomousMath/DimensionGrowth/DimensionGrowth/FiniteWitness.lean) gives a finite metric space for each proposed pair of bounds.

## Formal verification

Lean proves the threshold in Theorem 1.3, the density threshold and counterexamples in Theorem 1.5, and the local color reduction bounds underlying Proposition 3.4. The proofs use a word metric defined by longest common contiguous substrings.

For the finite-ball example in Theorem 1.5(3), [the three growth functions](../../lean/AutonomousMath/DimensionGrowth/DimensionGrowth/Factor.lean#L51) are explicit. Both cover functions equal $2\lfloor t\rfloor$ at every $t>0$. The coloring function jumps from zero to infinity at $t=1$.

**The connected graph of maximum degree three in Theorem 1.2 has a written proof.** Its separation of dimension growth functions, including the prescribed slow growth, lies outside the Lean development. The paper addresses the metric-space question of [Dranishnikov and Sapir](https://arxiv.org/abs/1008.3868v4) and the cover questions of [Dydak](https://doi.org/10.1017/S1446788715000312).

[Proof guide](../../lean/AutonomousMath/DimensionGrowth/) · [Build and kernel replay log](../../lean/AutonomousMath/DimensionGrowth/lean-check.log) · [Independent checks](../../computational/019-dimension-growth/)

OpenAI Codex conducted the research, prepared the manuscript and wrote the proofs and tests under Ryo Fukano's direction. Human verification and peer review are pending. The formal checks establish the Lean statements. They do not establish priority. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Cite [this version](CITATION.cff) with its Git revision. This GitHub preprint has no DOI. The [manifest](SHA256SUMS) covers the paper, proofs, computations and notes.
