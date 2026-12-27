# Tetrahedron

[Research note 005](../../../preprints/005-tetrahedron/) · [Submission records](records.json) · [Verifier](verify.py)

## Provenance

`Submitted/` preserves the UTF-8 Lean sources returned by Prove2Me. Ryo Fukano submitted these as `ryo`. The JSON file records submission and acceptance timestamps and a SHA-256 digest of each source. These dates document the formal entries on Prove2Me. They do not establish global priority.

| Source | Prove2Me target | Accepted (UTC) |
| --- | --- | --- |
| [Tetrahedron](Submitted/Tetrahedron.lean#L1282) | [tetrahedron_two_vertex_quasigeodesic_edge](https://prove2.me/theorems/88853e9f-f035-596d-ab1c-dabd434f7902) | [2026-12-27 12:49:01](https://prove2.me/submissions/ac5bdedb-fe9c-432f-96f8-e1379e3ea58f) |

## Reproduction

Use Python 3.10 or later and Lean 4.33.1 with Lake. In this directory run

```sh
lake exe cache get
python verify.py
```

The verifier rebuilds in a fresh temporary directory and checks the axiom report of each submission. With a populated cache for the same manifest, use `python verify.py --lean /path/to/lean --packages /path/to/.lake/packages`. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [the build report](BUILD.md).

For interactive inspection, `python verify.py --generate-only` creates Lean modules in `.lake/replay`. Then `lake build Tetrahedron` builds this local target. The generated modules add Lean's module header and axiom reports. Use the verifier for the full checks.

## Attribution

The proof sources and the original submitted explanation are covered by the [Prove2Me public contribution terms](https://prove2.me/terms) and [Apache 2.0](../../../LICENSES/Apache-2.0.txt). The paper and original research notes are covered by [CC BY 4.0](../../../LICENSES/CC-BY-4.0.txt). See the [AI disclosure](../../../AI_DISCLOSURE.md).
