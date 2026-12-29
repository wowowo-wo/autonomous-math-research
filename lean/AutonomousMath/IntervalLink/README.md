# Single linkage on every interval

[Paper](../../../preprints/027-interval-linkage/) · [Theorem index](../../CONTENTS.md) · [Kernel log](lean-check.log) · [Constructions and tests](../../../computational/027-interval-linkage/)

After [setting up Mathlib](../../../REPRODUCING.md#mathlib), run `python3 verify.py 027 --lean /path/to/lean` at the repository root with Lean 4.36.0.

## Finite bounds

* [RowsUpper](IntervalLink/RowsUpper.lean) extends the test on the span of each pair to every interval. The test uses functions constant on edges below the threshold.
* [UltraExact](IntervalLink/UltraExact.lean) gives a metric forcing every pair at stretch one. [Ultra](IntervalLink/Ultra.lean) treats arbitrary finite stretch with a different example.
* [Mass](IntervalLink/Mass.lean) gives the first upper bound by charging the growth of the two components at each retained edge. [CutBound](IntervalLink/CutBound.lean) gives the second upper bound for stretch strictly larger than two. The charge in [CutPack](IntervalLink/CutPack.lean) is a decrease in packing number.
* [Cost](IntervalLink/Cost.lean) and [Force](IntervalLink/Force.lean) construct a metric and a separating cut for each prescribed move at stretch two. [Repeat](IntervalLink/Repeat.lean) and [Lower](IntervalLink/Lower.lean) count the moves and pass to arbitrary sufficiently large sizes.
* [Bounds](IntervalLink/Bounds.lean) collects the conclusions for graphs and for linear presentations. In particular, the lower bounds count relations even when extra generators are free.

## Linear presentations

The proof adapts the quotient and interleaving arguments of [020](../ComponentCosts/). [Components](IntervalLink/Components.lean) relates the cost to lists of rows. [RowsLower](IntervalLink/RowsLower.lean) proves `Linear.forced_block` by summing coefficients on one side of a cut and `Linear.budget_hits` by separating rows according to their birth intervals.

The statements use explicit finite inequalities. The minimax path interpretation, the identification of the quotient with component spaces and the asymptotic notation are explained in the paper.
