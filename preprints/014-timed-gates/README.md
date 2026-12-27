# Timed Crossover Gates for Nine Sandpile Neighborhoods

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 014 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/014-timed-gates/)

Concha-Vega and Perrot conjectured that ten subsets of the Moore neighborhood admit no timed crossover in the parallel sandpile model. Three explicit configurations give timed crossovers for nine of them, including the full Moore neighborhood. In both single-input experiments the designated output fires for the first time at the same delay, and both transverse sides stay silent through that delay. For the remaining neighborhood, code 35, each firing advances exactly one row per time step. This prevents equal delays in the two directions.

## Evidence and limitations

[Problem source](https://arxiv.org/abs/2506.21084) · [Lean declarations and log](../../lean/AutonomousMath/TimedGates/) · [Python checks](../../computational/014-timed-gates/)

The reported results use only standard Lean axioms. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
