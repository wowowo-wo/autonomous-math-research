# Total Acquisition on Hexagonal Parallelograms of Widths Five and Nine

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 009 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/009-hexagonal/)

We prove that the total acquisition number of the five-row hexagonal parallelogram of length n is ceil(n/6) for every n at least seven. We also prove that the nine-row board of length 32 needs ten stacks, disproving the proposed volume formula for all lengths at width nine. The new arguments concern lower bounds. The upper-bound certificates in Bases.lean are adapted from Hervé Hocquard, arXiv:2612.32412v3, CC BY 4.0. Both results are formalized in Lean 4.36.0. One width-five finite check uses native_decide.

## Evidence and limitations

[Problem source](https://arxiv.org/abs/2612.32412v3) · [Lean declarations and log](../../lean/AutonomousMath/Hexagonal/) · [Python checks](../../computational/009-hexagonal/)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
