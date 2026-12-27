# Autonomous Mathematical Research

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X)

This repository pairs mathematical manuscripts with Lean proofs and independent computational checks. Results have stable identifiers across revisions. [History](history.md) records when they appeared.

**Verification status.** Lean 4.36.0 checked the formal proofs. No human has verified the results or checked that the formal statements match the original questions. OpenAI Codex assisted with research and writing. See [disclosure and limits](AI_DISCLOSURE.md).

[利用ガイド / Usage](USAGE.md) · [AI agent instructions](AGENTS.md)

## Research

| ID | Question | Manuscript | Lean |
| --- | --- | --- | --- |
| 001 | [Which square Lights Out boards have nullity two?](preprints/001-lights-out/) | [PDF](preprints/001-lights-out/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25697964) | [LightsOut](lean/AutonomousMath/LightsOut/) |
| 002 | [How long can a spider graph take to cool?](preprints/002-spider-cooling/) | [PDF](preprints/002-spider-cooling/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698018) | [SpiderCooling](lean/AutonomousMath/SpiderCooling/) |

[Overview](overview.pdf) · [Catalogue](CONTENTS.md) · [Reproduction guide](REPRODUCING.md) · [Licenses](LICENSE.md)

日本語の解説は [Lights Out](research_notes/001-lights-out/README.md) と [クモ型木の冷却数](research_notes/002-spider-cooling/README.md) にあります。

## Verification and citation

Run `python verify.py --quick` to check file integrity. To rebuild one proof and run its independent tests, use `python verify.py 001 --lean /path/to/lean` or substitute `002`.

Each preprint has its own `CITATION.cff`. Use the [repository citation](CITATION.cff) for the collection as a whole.
