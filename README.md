# Autonomous Mathematical Research

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X)

This repository collects mathematical research developed with AI assistance. Each `YYYYMMDD/` directory contains one collection, with its own proofs, verification instructions, AI disclosure and citation metadata. The directory date identifies the collection. Publication dates may differ.

研究成果を日付ごとにまとめています。各回のページから、トピック別の解説、証明、検証手順をたどれます。

## Collections

| Date | Topics | Verification |
| --- | --- | --- |
| [2026-12-27](20261227/README.md) | [Square Lights Out and Boyles’s conjectures](20261227/lights-out/README.md) · [Cooling numbers of spider graphs](20261227/spiders/README.md) | [Lean 4.36.0](20261227/REPRODUCING.md) · [No human verification](20261227/AI_DISCLOSURE.md) |

## Reproduce a collection

Choose a date above and follow the instructions in its `REPRODUCING.md`. For example, from the repository root, check the file hashes for the first collection with

```sh
python 20261227/verify.py --quick
```

## Citation and licensing

For a specific result, cite the `CITATION.cff` in its dated directory. For the repository as a whole, use the [repository citation](CITATION.cff). See [licensing terms](LICENSE.md) for code, proofs and documentation.
