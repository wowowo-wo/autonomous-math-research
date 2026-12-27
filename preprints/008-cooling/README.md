# Sharp Cooling Bounds and Exact Spectra for Lexicographic Graph Products

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 008 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/008-cooling/)

Let n be the cooling number of a connected base graph with at least two vertices. For triangle-free bases the product has cooling number at most floor(4n/3) + 1. Trees realize every integer from n to this bound. For general connected bases the sharp upper bound is floor(3n/2), except at n = 3 where it is 5. We determine every intermediate value and give exact formulas for path and cycle bases with any nonempty second factor. Lean checks the formal statements in a graph model with specified shortest-path distances. No human has verified the results or their correspondence with the original questions.

## Evidence and limitations

[Problem source](https://arxiv.org/abs/2606.12330) · [Lean declarations and log](../../lean/AutonomousMath/Cooling/) · [Python checks](../../computational/008-cooling/)

The reported results use only standard Lean axioms. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
