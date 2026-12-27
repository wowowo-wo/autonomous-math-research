# 009 · Total Acquisition on Hexagonal Parallelograms of Widths Five and Nine

[Manuscript](../../../preprints/009-hexagonal/paper.pdf) · [Verification log](lean-check.log) · [Reproduction guide](../../../REPRODUCING.md)

- [`Hex.Five.mean`](R009Minimum5.lean#L10)
- [`Hex.Five.minimum`](R009Minimum5.lean#L14)
- [`Hex.Bands.minimum`](R009Minimum9.lean#L94)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. See the paper for definitions and any steps connecting the formal model to the stated question. No human has verified that correspondence.

From the repository root, run `python verify.py 009 --lean /path/to/lean` with Lean 4.36.0.

Numerical witnesses in `Bases.lean` are adapted from [Hervé Hocquard](https://arxiv.org/abs/2612.32412v3), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We converted the data to Lean trees for verification.
