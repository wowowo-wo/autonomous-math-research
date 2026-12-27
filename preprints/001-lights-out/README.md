# Two Conjectures of Boyles on Square Lights Out: A Proof and a Counterexample in Lean 4

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X) · 001 · 0.1.0-rc1

Version 0.1.0-rc1 · [10.5281/zenodo.25697964](https://doi.org/10.5281/zenodo.25697964)

All versions · [10.5281/zenodo.25697963](https://doi.org/10.5281/zenodo.25697963)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Bibliography](references.bib) · [Citation](CITATION.cff)

For square Lights Out we construct a basis of two quiet patterns for every board of side 2·3ᵏ − 1 with positive integer k, proving Boyles’s Conjecture 5.1. We disprove Conjecture 5.2 at a = 57 and k = 2. The kernel is trivial for side 56 and nontrivial for side 3248. The counterexample relies on two native_decide computations and hence on Lean’s compiler and runtime. The exact nullity 36 for side 3248 is a separate Python calculation. The archive contains Lean 4.36.0 proofs, Python checks and Japanese proof notes. OpenAI Codex assisted with the research, proofs, tests and documentation. No human has verified the results or checked that the formal statements match the original questions. Code and proofs are licensed under Apache-2.0 and original documentation under CC BY 4.0.

[Original question](https://arxiv.org/abs/2202.09878) · [Lean proofs](../../lean/AutonomousMath/LightsOut/) · [Python checks](../../computational/001-lights-out/) · [日本語の解説](../../research_notes/001-lights-out/README.md)

## Reproduce this result

Run `tectonic paper.tex` here to build the PDF. From the archive or repository root run `python verify.py 001 --lean /path/to/lean` with Python 3.10 or later and Lean 4.36.0. Use `--quick` instead of `--lean /path/to/lean` to check only the manifest.
