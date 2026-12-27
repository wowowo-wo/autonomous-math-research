# 010 · Full Sweeps of Elementary Cellular Automaton Rule 57

[Manuscript](../../../preprints/010-rule57/paper.pdf) · [Verification log](lean-check.log) · [Reproduction guide](../../../REPRODUCING.md)

- [`Sweeps.attainable`](R010Cardinal.lean#L60)
- [`Sweeps.strictIff`](R010Converse.lean#L71)
- [`Sweeps.Three.bijections`](R010Three.lean#L161)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. See the paper for definitions and any steps connecting the formal model to the stated question. No human has verified that correspondence.

From the repository root, run `python verify.py 010 --lean /path/to/lean` with Lean 4.36.0.
