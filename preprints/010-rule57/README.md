# Full Sweeps of Elementary Cellular Automaton Rule 57

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 010 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/010-rule57/)

We characterize the Boolean maps realized by a sequence of full sweeps of rule 57 on a ring. In each sweep every site updates once, with arbitrary ties. On three sites exactly the permutations occur. For $n\ge4$, the strictly sequential sweeps generate the alternating group on configurations. With ties, a nonpermutation is attainable precisely when one can choose $2^{n-3}$ disjoint pairs of inputs with equal outputs within each pair. We give a synthesis procedure from a truth table.

## Evidence and limitations

[Problem source](https://arxiv.org/abs/1208.2762) · [Lean declarations and log](../../lean/AutonomousMath/Rule57/) · [Python checks](../../computational/010-rule57/)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
