# Which Merge Times Determine a Finite Metric up to Bounded Error?

Ryo Fukano · 026 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/MergeRanks/) · [Decoder and tests](../../computational/026-merge-ranks/) · [日本語](../../research_notes/026-merge-ranks/)

Take every labeled sample of $k$ points. On each sample, read selected entries of the sorted list of edge lengths in a minimum spanning tree. The identities of the edges are lost. Which entries suffice to estimate all distances?

**Theorem 1.1.** A bounded factor is possible exactly when the selected comparisons of component counts distinguish all partitions. A numerical criterion in terms of the gaps between ranks decides this. Whenever it holds, the best factor is $\sqrt{2}$, and ultrametrics are recovered exactly among ultrametrics.

For example, on samples of six points, the first, penultimate and last times suffice at 14 labels. At 13 labels the same data can come from two metrics with an arbitrarily large ratio on a single pair. With all five times, 11 labels suffice.

[022](../022-triple-reports/) covers both times on triples, including noisy readings. The present paper assumes exact readings and treats arbitrary sample sizes and rank choices. The [formalization](../../lean/AutonomousMath/MergeRanks/) proves the criterion, the optimal factor and the numerical decoder. The minimum spanning tree interpretation, complexity analysis and sample budget corollaries have written proofs.

Run `python3 verify.py 026 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
