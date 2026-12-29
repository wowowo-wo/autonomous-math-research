# The Cost of Hierarchy in Customizable Hub Labeling

Ryo Fukano · 024 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/Hierarchy/) · [Checks](../../computational/024-customizable-hubs/) · [日本語](../../research_notes/024-customizable-hubs/)

Suppose that every path in a finite graph contains an entry shared by its two endpoint labels. A hierarchy imposes one priority order on the graph. A vertex may store only itself and vertices of higher priority. [Blum and Storandt](https://doi.org/10.1007/978-3-031-22105-7_31) asked whether the logarithmic upper bound for the ratio of minimum average sizes could be improved.

* **Theorem 1.1.** A hierarchy costs at most 20,289 times the supplied weighted sum. Each stored vertex has a positive price independent of the owner. Only owners of positive weight need to supply labels.
* **Theorem 1.2.** Given labels for all vertices, one order bounds each row cost by 8,116,000 times its original price. The order is independent of the query frequencies.

The weighted argument enumerates separators computed directly from pairs of rows. The second theorem adds a uniform amount to the input weights in each iteration and uses the search theorem of [023](../023-component-search/). Both constructions run in deterministic polynomial time for rational data. The constants are upper bounds. Odd cliques give a lower bound approaching two for the simultaneous comparison.

Lean proves the cost bounds, a quadratic bound on the length of the list of orders used for the simultaneous comparison, and the clique lower bound. See the [formal scope](../../lean/AutonomousMath/Hierarchy/README.md). The running time is analyzed in the paper.

Run `python3 verify.py 024 --lean /path/to/lean` at the repository root after [setting up Mathlib](../../REPRODUCING.md#mathlib). [Manifest](SHA256SUMS) · [AI disclosure](../../AI_DISCLOSURE.md). No DOI, human verification or peer review.
