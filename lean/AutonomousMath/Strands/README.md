# 012 · Purity of Noncrossing Gliders in Stranded Cellular Automata

[Manuscript](../../../preprints/012-strands/paper.pdf) · [Verification log](lean-check.log) · [Reproduction guide](../../../REPRODUCING.md)

- [`Strand.pureGlider`](R012Main.lean#L82)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. See the paper for definitions and any steps connecting the formal model to the stated question. No human has verified that correspondence.

From the repository root, run `python verify.py 012 --lean /path/to/lean` with Lean 4.36.0.
