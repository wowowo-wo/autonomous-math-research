# Purity of Noncrossing Gliders in Stranded Cellular Automata

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 012 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/012-strands/)

Every noncrossing periodic diagram of finitely many strands with nonzero drift admits a turning rule generating the same diagram with the purity bit set to straight. This answers the existence question following Corollary 7.20 of Alexa Renner, arXiv:2601.21007. We treat both full-parent and incoming-only readings of the rule. For the full-parent reading a finite graph at each boundary leaves two possible rules. A parity argument excludes one, and the other forces a nonempty column to repeat indefinitely. Lean 4.36.0 verifies the theorem for ordered strand tracks, with native_decide used for finite computations.

## Evidence and limitations

[Problem source](https://arxiv.org/abs/2601.21007) · [Lean declarations and log](../../lean/AutonomousMath/Strands/) · [Python checks](../../computational/012-strands/)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
