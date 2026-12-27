# Patrol Capture on Grids and Chordal Graphs

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 006 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/006-patrol/)

A cop announces a walk and must catch a robber who knows the entire walk. On a rectangular grid, the minimum capture radius is half the shorter side rounded down. A finite certificate of affine inequalities proves the lower bound simultaneously for all sizes. On chordal graphs we disprove Conjecture 5.3 of Chiarelli, Dorbec, Stojaković and Taranenko. For every integer radius at least two, a clique with four attached paths attains that radius without either proposed weak retract.

## Evidence and limitations

[Problem source](https://arxiv.org/abs/2603.08052v2) · [Lean declarations and log](../../lean/AutonomousMath/Patrol/) · [Python checks](../../computational/006-patrol/)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
