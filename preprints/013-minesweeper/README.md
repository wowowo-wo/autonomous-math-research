# Fours and Sevens on the Infinite Minesweeper Grid

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 013 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/013-minesweeper/)

On the infinite Minesweeper grid the greatest possible number of fours per mine tends to 3/2, but no finite nonempty configuration attains this ratio. A local discharging certificate proves the strict inequality. For sevens we determine the maximum for every positive number of mines and the minimum number of mines needed for any prescribed target. The formula corrects entries 10 and 27 of OEIS A302931, revision 8. Lean checks both results. The proof for fours uses native_decide and additionally trusts the Lean compiler and runtime. No human has verified the results or the correspondence with the questions.

## Evidence and limitations

[Problem source](https://oeis.org/A302928) · [Lean declarations and log](../../lean/AutonomousMath/Minesweeper/) · [Python checks](../../computational/013-minesweeper/)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
