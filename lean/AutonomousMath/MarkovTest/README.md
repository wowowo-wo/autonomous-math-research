# MarkovTest

[Research note 003](../../../preprints/003-markov/) · [Submission records](records.json) · [Verifier](verify.py)

## Provenance

`Submitted/` preserves the UTF-8 Lean sources returned by Prove2Me. Ryo Fukano submitted these as `ryo`. The JSON file records submission and acceptance timestamps and a SHA-256 digest of each source. These dates document the formal entries on Prove2Me. They do not establish global priority.

| Source | Prove2Me target | Accepted (UTC) |
| --- | --- | --- |
| [Markov](Submitted/Markov.lean#L4545) | [TCS500.Atlas.TCS3906](https://prove2.me/theorems/1541a961-33aa-5caa-a212-2ad9121fa14d) | [2026-12-25 21:13:58](https://prove2.me/submissions/e50793b9-733c-4ebc-9ffb-9bee9748f5d2) |

## Reproduction

Use Python 3.10 or later and Lean 4.33.1 with Lake. In this directory run

```sh
lake exe cache get
python verify.py
```

The verifier rebuilds in a fresh temporary directory and checks the axiom report of each submission. With a populated cache for the same manifest, use `python verify.py --lean /path/to/lean --packages /path/to/.lake/packages`. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [the build report](BUILD.md).

For interactive inspection, `python verify.py --generate-only` creates Lean modules in `.lake/replay`. Then `lake build MarkovTest` builds this local target. The generated modules add Lean's module header and axiom reports. Use the verifier for the full checks.

## Attribution

The proof sources and the original submitted explanation are covered by the [Prove2Me public contribution terms](https://prove2.me/terms) and [Apache 2.0](../../../LICENSES/Apache-2.0.txt). The paper and original research notes are covered by [CC BY 4.0](../../../LICENSES/CC-BY-4.0.txt). See the [AI disclosure](../../../AI_DISCLOSURE.md).

The TCS500 definitions are by Václav Rozhoň, [Atlas source edition 59bcdc22](https://github.com/vaclavrozhon/atlas/tree/59bcdc22affdca1f5b84162a707ff9948f276023). The replay exports the shared definitions and makes the inferred return type of the auxiliary definition `probable` explicit as `Prop`.
