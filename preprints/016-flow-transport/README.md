# Flow Sparsification by Finite Metric Transport

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 016 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/016-flow-transport/)

How small a graph can preserve the traffic that a network can route among $k$ terminals? For every $0<\varepsilon\le1$, the paper constructs a graph whose size depends only on $k$ and $\varepsilon$. Every demand routable in the input remains routable in the output. In the other direction, scaling by $1/(1+\varepsilon)$ suffices.

## Formal verification

**Lean 4.36.0 verifies the existence, quality and size bound in Theorem 1.1. The deterministic running-time bound for rational input is proved in Section 5 and has not been formalized.** Lean also verifies the finite transport theorem (Theorem 1.2).

- [Simple output graph](../../lean/AutonomousMath/FlowTransport/FlowSimple.lean) and [rational capacities](../../lean/AutonomousMath/FlowTransport/FlowMain.lean)
- [Finite transport on a box](../../lean/AutonomousMath/FlowTransport/FlowTransport.lean) and [rational transport plans](../../lean/AutonomousMath/FlowTransport/FlowProjection.lean)
- [Proof guide](../../lean/AutonomousMath/FlowTransport/) · [Build log](../../lean/AutonomousMath/FlowTransport/lean-check.log) · [Independent finite checks](../../computational/016-flow-transport/check.py)

The formal proofs use only standard Lean axioms. OpenAI Codex assisted with the proofs, formalization, exposition and computations. Independent human verification is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and the Git revision you consulted. This GitHub preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
