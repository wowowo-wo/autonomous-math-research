# Equal Radii and the Helly Gap of a Graph

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 021 · 0.1.0-rc1

[Paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/021-helly-gap/)

If every two balls in a graph intersect, how much must all radii increase before a single vertex lies in every ball? Write $α$ for the worst required increase and $β$ for its restriction to equal radii. We use integer radii in finite connected graphs with unit edges.

## Results

When $β=0$, the graph is Helly. When $β=1$, even a bipartite subgraph of the square grid can have arbitrarily large $α$. This answers [Dragan and Guarnera, Section 7](https://arxiv.org/abs/2005.01921) and [Chalopin et al., Question 8.11](https://arxiv.org/abs/2503.15011).

* For diameter at most $D$ and $β≤a$, the largest possible $α$ has order $a\log(1+D/a)$.
* For order at most $n$ and $β≤a$, if error $a$ also suffices for triples of arbitrary radii, the maximum has order $a\log(1+\log(1+n/a))$.
* Testing all families with one exceptional radius determines $α$ within a factor of five. Both smaller and larger exceptions are necessary.

## Evidence

[Lean statements](../../lean/CONTENTS.md) · [Proof guide](../../lean/AutonomousMath/HellyGap/) · [Kernel replay and axiom reports](../../lean/AutonomousMath/HellyGap/lean-check.log) · [Finite checks](../../computational/021-helly-gap/)

The Lean proofs establish both orders of growth, the factor-five test and the two examples separating the orientations of the exception. The paper also gives a VC dimension estimate and its consequence for graphs excluding a fixed minor. Those two arguments have written proofs only.

OpenAI Codex conducted the research, wrote the paper and prepared the proofs and checks under Ryo Fukano's direction. Human verification and peer review are pending. Formal verification does not establish priority or the fidelity of the formal statements to the manuscript. See the [disclosure](../../AI_DISCLOSURE.md).

Cite [this version](CITATION.cff) together with its Git revision. This GitHub preprint has no DOI. The [manifest](SHA256SUMS) covers the paper, proofs, checks and notes.
