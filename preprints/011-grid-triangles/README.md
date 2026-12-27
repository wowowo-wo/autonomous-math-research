# The Largest Triangle Cut Out by Three Grid Lines

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 011 · 0.1.0-rc1

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/011-grid-triangles/)

Three lines, each through two points of an $n$ by $n$ unit grid, can enclose a triangle much larger than the grid itself. For $n\ge4$ we prove that the largest area is $((n-2)^2+1)^2$, as proposed by Giovanni Resta. We classify all maximizing triples up to the symmetries of the square. A bound in terms of three integer determinants reduces large grids to two cases. The small grids admit a finite verification using integer arithmetic.

## Evidence and limitations

[Problem source](https://oeis.org/A234566) · [Lean declarations and log](../../lean/AutonomousMath/GridTriangles/) · [Python checks](../../computational/011-grid-triangles/)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. OpenAI Codex developed the arguments, formalization, checks and manuscript. Human verification of the results and their correspondence with the source questions is pending. See the [disclosure](../../AI_DISCLOSURE.md).

## Citation

Use the [citation metadata](CITATION.cff) and a permalink to the Git revision you consulted. This preprint has no DOI. [File hashes](SHA256SUMS) cover all four directories for this result.
