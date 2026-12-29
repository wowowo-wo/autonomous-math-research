# Hierarchy in customizable hub labeling

[Paper](../../../preprints/024-customizable-hubs/) · [Theorem index](../../CONTENTS.md) · [Kernel log](lean-check.log) · [Finite checks](../../../computational/024-customizable-hubs/)

After [setting up Mathlib](../../../REPRODUCING.md#mathlib), run `python3 verify.py 024 --lean /path/to/lean` at the repository root with Lean 4.36.0.

## Weighted comparison

[Canonical](Hierarchy/Canonical.lean) defines the all-path property by the absence of a walk avoiding the intersection of two rows. Removing loops gives the equivalent simple-path formulation. It proves that the canonical labels of an order cover all paths and are minimal for that order. Smaller natural number ranks mean higher priority.

[Weighted](Hierarchy/Weighted.lean) proves `weighted` for all finite simple graphs with positive vertex prices and nonnegative demands. The order has distinct ranks. The hypothesis `Covers` concerns only pairs with positive demand. Vertices of zero demand can occur anywhere on a walk.

* [Loss](Hierarchy/Loss.lean) accounts for the entries that disappear after a deletion. [Barrier](Hierarchy/Barrier.lean) bounds the price of a separator computed without knowing the future deletions.
* [Four](Hierarchy/Four.lean) uses finite sums over four ordered samples. [Giants](Hierarchy/Giants.lean) and [Hit](Hierarchy/Hit.lean) prove the contradiction in the graph.
* [Best](Hierarchy/Best.lean) maximizes the mass retained by stable subsets. [Choices](Hierarchy/Choices.lean) shows that the cheapest balanced barrier works for every eligible subset. The maximum is used in the proof alone.
* [Potential](Hierarchy/Potential.lean) charges a shift of one scale against the difference of two endpoint terms. [Combine](Hierarchy/Combine.lean) joins the orders constructed in the recursion.

## One order for all rows

[Floor](Hierarchy/Floor.lean) bounds the price ratio of every row returned after increasing all input weights by the same amount. It proves a list length of $(40578\cdot40579\cdot n)^2$ for $n>0$. [OneOrder](Hierarchy/OneOrder.lean) proves `one_order` including the empty case. [Clique](Hierarchy/Clique.lean) rules out every simultaneous factor below two.

The package includes the finite search proofs of [023](../HubLabels/) to allow separate verification. It reuses Price, Region, Join, Hood, Prefix, Retain, Round, Cut, Scale, Budget, Scales and Weights in the Hierarchy namespace. Search uses the rank and score definitions and the component search part of that argument. The potential used for the weighted comparison here is specific to hub labels.

The proofs give mathematical guarantees for the resulting orders. The equivalence with a distance data structure, bit complexity and polynomial running time are treated in the paper. The finite checks are independent of the proof terms.
