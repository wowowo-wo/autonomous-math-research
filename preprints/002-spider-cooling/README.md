# A Polynomial-Time Algorithm for the Cooling Number of Spider Graphs, Formalized in Lean 4

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X) · 002 · 0.1.0-rc1

Version 0.1.0-rc1 · [10.5281/zenodo.25698018](https://doi.org/10.5281/zenodo.25698018)

All versions · [10.5281/zenodo.25698017](https://doi.org/10.5281/zenodo.25698017)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Bibliography](references.bib) · [Citation](CITATION.cff)

We give an algorithm for computing the cooling number and deciding threshold queries for spider graphs with arbitrary positive arm lengths. The number of arms is part of the input. Lean proves correctness and polynomial bounds in the number of vertices under a specified cost model. A separate written argument relates the model to word RAM operations. The bound does not imply polynomial time in the bit length of compressed arm lengths. The archive contains Lean 4.36.0 proofs, Python checks and Japanese proof notes. OpenAI Codex assisted with the research, proofs, tests and documentation. No human has verified the results or checked that the formal statements match the original questions. Code and proofs are licensed under Apache-2.0 and original documentation under CC BY 4.0.

[Original question](https://arxiv.org/abs/2606.12330) · [Lean proofs](../../lean/AutonomousMath/SpiderCooling/) · [Python checks](../../computational/002-spider-cooling/) · [日本語の解説](../../research_notes/002-spider-cooling/README.md)

## Reproduce this result

Run `tectonic paper.tex` here to build the PDF. From the archive or repository root run `python verify.py 002 --lean /path/to/lean` with Python 3.10 or later and Lean 4.36.0. Use `--quick` instead of `--lean /path/to/lean` to check only the manifest.
