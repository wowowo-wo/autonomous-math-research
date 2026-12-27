# 013 · Fours and Sevens on the Infinite Minesweeper Grid

[Manuscript](../../../preprints/013-minesweeper/paper.pdf) · [Verification log](lean-check.log) · [Reproduction guide](../../../REPRODUCING.md)

- [`P14.main`](R013Main.lean#L5)
- [`Sevens.minimum`](R013Exact.lean#L5)
- [`Sevens.exact_count`](R013Exact.lean#L9)
- [`Sevens.maximum`](R013Exact.lean#L16)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. See the paper for definitions and any steps connecting the formal model to the stated question. No human has verified that correspondence.

From the repository root, run `python verify.py 013 --lean /path/to/lean` with Lean 4.36.0. Prepare Mathlib first as described in the guide.

The log retains five lint warnings for unused tactics or sequencing in `R013Bits.lean` at lines 22 and 27, and two for unused names in `R013Tiles.lean` at line 88 and `R013Cover.lean` at line 11. The verifier checks the reported axiom dependencies.
