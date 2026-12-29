# Sharp Recovery of Metrics from Triple Merge Times

Ryo Fukano · 022 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/TripleReports/) · [Finite checks](../../computational/022-triple-reports/) · [日本語](../../research_notes/022-triple-reports/)

For each labeled triple we observe the two shortest distances in order, without the pairs realizing them. An adversary may change each number by a factor of at most $Q$. The output must be a metric on the original labels.

For $n\ge5$ the sharp error factor is $\sqrt{Q^6+Q^2}$. A single estimator attains this for every $Q\ge1$. We also recover the metric obtained by retaining, at each threshold, only edges of length at least the threshold in components of size at least five. This target is determined exactly by noiseless reports. Its sharp factor for known $Q$ is the smaller of $Q^5$ and the full-metric bound.

When $Q^4>(1+\sqrt5)/2$, an estimator exact at $Q=1$ must pay a strictly larger factor than the known-noise optimum for the truncated metric. The same threshold governs continuity and the minimum order of a fixed sample of triples.

The [theorem index](../../lean/CONTENTS.md) and [scope](../../lean/AutonomousMath/TripleReports/README.md) distinguish the formal statements from the finite algorithms in the paper. Run `python3 verify.py 022 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). See [file hashes](SHA256SUMS) and the [AI disclosure](../../AI_DISCLOSURE.md). The paper has no DOI and has received no human verification or peer review.
