# 006 · Patrol Capture on Grids and Chordal Graphs

[Manuscript](../../../preprints/006-patrol/paper.pdf) · [Verification log](lean-check.log) · [Reproduction guide](../../../REPRODUCING.md)

- [`Rect.wins_iff`](R006Main.lean#L16)
- [`Rect.machine_sound`](R006Sound.lean#L83)
- [`Rect.gridChecked`](R006Data.lean#L8)
- [`Four.refutation`](R006Retract.lean#L177)

At least one proof here uses `native_decide`. Its correctness also depends on the Lean compiler and runtime. See the paper for definitions and any steps connecting the formal model to the stated question. No human has verified that correspondence.

From the repository root, run `python verify.py 006 --lean /path/to/lean` with Lean 4.36.0.
