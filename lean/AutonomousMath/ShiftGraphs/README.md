# Asymptotic dimension and colorings of shift graphs

[Paper](../../../preprints/028-shift-graphs/) · [Theorem index](../../CONTENTS.md) · [Kernel log](lean-check.log) · [Finite tests](../../../computational/028-shift-graphs/)

Use Lean 4.36.0 and [the pinned Mathlib](../../../REPRODUCING.md#mathlib). Run `python3 verify.py 028 --lean /path/to/lean` at the repository root.

## Model

[Basic](ShiftGraphs/Basic.lean) represents a word by a function on natural numbers. Only the first $n$ entries matter. A zero-step path can replace the tail, and [Finite](ShiftGraphs/Finite.lean) proves that a coloring may also ignore it. `Path` records the signed displacement. `Near` forgets it and bounds the number of slides. `Colors` measures the diameter of each monochromatic chain in this ambient distance. `Proper D j P` uses the endpoints of walks of exactly $j$ steps.

## Main theorems

* [Log](ShiftGraphs/Log.lean) proves `palette_bounds` for the minimum palette and minimum ordinary chromatic numbers. The formula uses integer division. [Lower](ShiftGraphs/Lower.lean) uses monotone subsequences and a power set coloring. [Bit](ShiftGraphs/Bit.lean) compares a differing bit. [Fixed](ShiftGraphs/Fixed.lean) proves that the middle $n-10r$ entries agree throughout a component.
* [Family](ShiftGraphs/Family.lean) defines `AsdimLE` and `Sublinear`. A finite alphabet comes with an arbitrary linear order. [Classification](ShiftGraphs/Classification.lean) proves `classification` and `dichotomy`. [Refine](ShiftGraphs/Refine.lean) transfers one large multiple of a gap back to the gap itself. [Two](ShiftGraphs/Two.lean) uses local minima with ties.
* [Linear](ShiftGraphs/Linear.lean) proves `linear_tail`. At each fixed scale $r$, every sufficiently late graph has a two-coloring with diameter bound $3274r$. The index can depend on $r$. [Greedy](ShiftGraphs/Greedy.lean) handles the words outside the periodic set. [PhaseMove](ShiftGraphs/PhaseMove.lean), [Band](ShiftGraphs/Band.lean) and [Track](ShiftGraphs/Track.lean) control the two margins on that set. [Combine](ShiftGraphs/Combine.lean) joins the two colorings.
* [Levels](ShiftGraphs/Levels.lean) proves `Levels.first_bad_scale` by advancing a layer modulo $L$ while allowing arbitrary changes of a second coordinate.

The graph with Property A, the local estimate for arbitrary balls and the subdivision example have written proofs. The finite checks use separate implementations.
