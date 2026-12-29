# Selecting merge times

[Paper](../../../preprints/026-merge-ranks/) · [Theorem index](../../CONTENTS.md) · [Kernel log](lean-check.log) · [Decoder and tests](../../../computational/026-merge-ranks/)

After [setting up Mathlib](../../../REPRODUCING.md#mathlib), run `python3 verify.py 026 --lean /path/to/lean` at the repository root with Lean 4.36.0.

## Main theorems

[Selection](MergeRanks/Selection.lean) proves `partition_criterion`, `bounded_iff`, `selection`, `ultra_iff` and `full_lists`. In particular, `selection` takes any finite set of labels with at least $k$ elements, $k\ge3$, and any set of valid indices. A metric estimator exists at factor $K$ if and only if the numerical conditions hold and $K\ge\sqrt 2$. The estimator of [MetricTimes](MergeRanks/MetricTimes.lean) receives the selected real-valued merge times. Extra entries can be arbitrary.

* [Basic](MergeRanks/Basic.lean) defines the comparisons using stable colorings. [Blocks](MergeRanks/Blocks.lean) provides colors corresponding to components. [Delete](MergeRanks/Delete.lean) extends the tests to one more label.
* [Necessity](MergeRanks/Necessity.lean) constructs pairs of indistinguishable partitions. [Metric](MergeRanks/Metric.lean) converts them to ultrametrics and also supplies the scaled supremum estimator and the sharp lower bound.
* [Keep](MergeRanks/Keep.lean) and [Read](MergeRanks/Read.lean) relate edge retention to comparisons on the given sample size alone. [Square](MergeRanks/Square.lean) proves that every retained pair is joined by at most two edges. The case of isolated vertices uses [Witness](MergeRanks/Witness.lean) and [Extension](MergeRanks/Extension.lean).
* [Decode](MergeRanks/Decode.lean) proves that the explicit estimator on every realizable report achieves the optimal factor. [Lengths](MergeRanks/Lengths.lean) scans the observed times with zero included. [Floyd](MergeRanks/Floyd.lean) proves the effect of the matrix updates in any pivot order visiting all labels.

The Lean definitions use real arithmetic and finite set operations. The running time, the interpretation using minimum spanning trees and the identification with degree-zero persistence are outside this formalization. The Python implementation is checked separately on examples.
