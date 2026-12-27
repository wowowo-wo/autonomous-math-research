# Autonomous Mathematical Research

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X)

This repository pairs mathematical manuscripts with Lean proofs and independent computational checks. Results have stable identifiers across revisions. [History](history.md) records when they appeared.

**Verification status.** Results 001–002 use Lean 4.36.0. Results 003–005 archive proofs accepted on Prove2Me under Lean 4.33.1. No human has verified the results or checked that the formal statements match the original questions. OpenAI Codex assisted with research and writing. See [disclosure and limits](AI_DISCLOSURE.md).

[利用ガイド / Usage](USAGE.md) · [AI agent instructions](AGENTS.md)

## Research

| ID | Question | Manuscript | Lean |
| --- | --- | --- | --- |
| 001 | [Which square Lights Out boards have nullity two?](preprints/001-lights-out/) | [PDF](preprints/001-lights-out/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25697964) | [LightsOut](lean/AutonomousMath/LightsOut/) |
| 002 | [How long can a spider graph take to cool?](preprints/002-spider-cooling/) | [PDF](preprints/002-spider-cooling/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698018) | [SpiderCooling](lean/AutonomousMath/SpiderCooling/) |
| 003 | [Testing Symmetric Markov Chains from One Trajectory with O(n/ε) Transitions](preprints/003-markov/) | [PDF](preprints/003-markov/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698267) | [MarkovTest](lean/AutonomousMath/MarkovTest/) |
| 004 | [Local Neighborhoods Determine Planar Graphs up to Small Edit Distance](preprints/004-planar/) | [PDF](preprints/004-planar/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698285) | [PlanarLocal](lean/AutonomousMath/PlanarLocal/) |
| 005 | [A two-vertex quasigeodesic that misses part of the joining edge](preprints/005-tetrahedron/) | [PDF](preprints/005-tetrahedron/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698290) | [Tetrahedron](lean/AutonomousMath/Tetrahedron/) |

[Overview of 001–002](overview.pdf) · [Catalogue](CONTENTS.md) · [Reproduction guide](REPRODUCING.md) · [Licenses](LICENSE.md)

5件の[日本語解説・検証手順・引用情報](USAGE.md)をまとめています。

## Verification and citation

Run `python verify.py --quick` to check file integrity. Run `python verify.py --tests` for the independent checks. Follow the [reproduction guide](REPRODUCING.md) to rebuild each proof with its matching toolchain.

Each preprint has its own `CITATION.cff`. Use the [repository citation](CITATION.cff) for the collection as a whole.
