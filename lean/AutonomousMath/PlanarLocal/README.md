# PlanarLocal

[Research note 004](../../../preprints/004-planar/) · [Submission records](records.json) · [Verifier](verify.py)

## Provenance

`Submitted/` preserves the UTF-8 Lean sources returned by Prove2Me. Ryo Fukano submitted these as `ryo`. The JSON file records submission and acceptance timestamps and a SHA-256 digest of each source. These dates document the formal entries on Prove2Me. They do not establish global priority.

| Source | Prove2Me target | Accepted (UTC) |
| --- | --- | --- |
| [Planar](Submitted/Planar.lean#L4) | [TCS500.Atlas.TCS4376](https://prove2.me/theorems/eb6ca652-925d-5dea-8239-14d4aad4f01d) | [2026-12-25 20:40:57](https://prove2.me/submissions/865b0abb-7064-4e1c-a5fe-a1486c1f7bba) |
| [Reduction](Submitted/Reduction.lean#L5791) | [ryo4376.Reduction](https://prove2.me/theorems/cc9a1025-a685-5ec5-a5d2-d063bc358928) | [2026-12-25 19:56:16](https://prove2.me/submissions/a0fd7122-334e-40fb-a3c4-05ae0fae3a9b) |
| [Prediction](Submitted/Prediction.lean#L21024) | [ryo4376.Prediction](https://prove2.me/theorems/8193a991-0893-520a-ab97-ab612d9d4541) | [2026-12-25 20:40:57](https://prove2.me/submissions/94054567-cf7b-4101-bea6-d44cf123bf72) |
| [PrivateLoss](Submitted/PrivateLoss.lean#L17577) | [ryo4376.PrivateLoss](https://prove2.me/theorems/4d6fbea6-f974-52b6-9d21-0cf424a3091d) | [2026-12-25 20:35:17](https://prove2.me/submissions/c89ac578-94fa-4b71-8c2e-4626f3e4ce50) |
| [PublicRound](Submitted/PublicRound.lean#L13303) | [ryo4376.PublicRound](https://prove2.me/theorems/ceb28a35-f9a7-5f42-b3e4-eb81c341ebba) | [2026-12-25 20:31:00](https://prove2.me/submissions/d4236257-6f20-4371-a344-ead872f76922) |
| [Sixth](Submitted/Sixth.lean#L16840) | [ryo4376.Sixth](https://prove2.me/theorems/351c5038-4c67-565d-a1a2-4812dcc5674e) | [2026-12-25 20:28:20](https://prove2.me/submissions/20da19fe-3f52-429d-8037-afa071e55234) |

## Reproduction

Use Python 3.10 or later and Lean 4.33.1 with Lake. In this directory run

```sh
lake exe cache get
python verify.py
```

The verifier rebuilds in a fresh temporary directory and checks the axiom report of each submission. With a populated cache for the same manifest, use `python verify.py --lean /path/to/lean --packages /path/to/.lake/packages`. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [the build report](BUILD.md).

For interactive inspection, `python verify.py --generate-only` creates Lean modules in `.lake/replay`. Then `lake build PlanarLocal` builds this local target. The generated modules add Lean's module header and axiom reports. Use the verifier for the full checks.

## Attribution

The proof sources and the original submitted explanation are covered by the [Prove2Me public contribution terms](https://prove2.me/terms) and [Apache 2.0](../../../LICENSES/Apache-2.0.txt). The paper and original research notes are covered by [CC BY 4.0](../../../LICENSES/CC-BY-4.0.txt). See the [AI disclosure](../../../AI_DISCLOSURE.md).

The TCS500 definitions are by Václav Rozhoň, [Atlas source edition 59bcdc22](https://github.com/vaclavrozhon/atlas/tree/59bcdc22affdca1f5b84162a707ff9948f276023). The replay exports the shared definitions and makes the inferred return type of the auxiliary definition `probable` explicit as `Prop`.

The supporting submissions contain adapted code from [Google DeepMind, formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) under Apache 2.0. The adaptations include a port to Lean 4.33.1 and consolidation of the sources. The replay exports the supporting theorems under their recorded names. Each submission keeps its own private copies of helper declarations.
