# How Many Different Clues Fit on a Super Minesweeper Board?

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 015 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/015-row-column-mines/)

On an $n$ by $n$ board, each empty cell displays the number of mines in its row and column together. For every $n\ge5$ the largest possible number of distinct clues is $2n-3$. The upper bound holds even if zero is absent. A triangular construction realizes every value from $0$ to $2n-4$ and proves a conjecture of Bubbler.

## Evidence and limitations

[Problem source](https://puzzling.stackexchange.com/questions/104656/all-values-in-a-6x6-super-minesweeper-grid#comment295788_104659) · [Lean declarations and log](../../lean/AutonomousMath/RowColumnMines/) · [Python checks](../../computational/015-row-column-mines/)

The reported results use only standard Lean axioms. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
