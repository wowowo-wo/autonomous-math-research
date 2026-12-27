# 011 · The Largest Triangle Cut Out by Three Grid Lines

[Manuscript](../../../preprints/011-grid-triangles/paper.pdf) · [Verification log](lean-check.log) · [Reproduction guide](../../../REPRODUCING.md)

- [`Resta.maximum`](R011Area.lean#L65)
- [`Resta.exampleMax`](R011Area.lean#L86)
- [`Resta.classification`](R011Area.lean#L123)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. See the paper for definitions and any steps connecting the formal model to the stated question. No human has verified that correspondence.

From the repository root, run `python verify.py 011 --lean /path/to/lean` with Lean 4.36.0. Prepare Mathlib first as described in the guide.
