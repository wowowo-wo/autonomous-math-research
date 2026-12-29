# HellyGap

This Lean 4.36.0 package accompanies [Equal Radii and the Helly Gap of a Graph](../../../preprints/021-helly-gap/paper.pdf). The [theorem index](../../CONTENTS.md) links to individual statements. Use the [Mathlib setup](../../../REPRODUCING.md#mathlib), select this package and run `python3 verify.py 021 --lean /path/to/lean` from the repository root.

## Conventions

[Exceptional](HellyGap/Exceptional.lean) defines compatibility by the inequalities on distances. The proof of `pairwise_intersection_iff` relates them to pairwise intersections in a connected graph. Graph distances, radii and errors are natural numbers. The unrestricted and restricted gaps use least errors. The existence lemmas require connectivity and finiteness. On the infinite example we state failure of every fixed bound directly.

## Reading the proofs

* [ExceptionalBounds](HellyGap/ExceptionalBounds.lean) compares the four gaps. [ExceptionalCenter](HellyGap/ExceptionalCenter.lean) expresses the one-exception test using approximate centers. [ExceptionalMetric](HellyGap/ExceptionalMetric.lean) treats real radii in metric spaces. It gives $6h$ for finite families and any error strictly greater than $6h$ for arbitrary families under the corresponding hypothesis.
* [ExceptionalRatio](HellyGap/ExceptionalRatio.lean) bounds the cost of successively halving the range of radii. [Graph](HellyGap/Graph.lean), [Size](HellyGap/Size.lean) and [Infinite](HellyGap/Infinite.lean) exhibit the obstruction from one smaller ball. [PlanarLog](HellyGap/PlanarLog.lean) proves the two diameter estimates in Theorem 1.1 with lower constant $1/20$ and upper constant $1792$. For general error budgets the proof uses subdivisions of the unit-error triangle and cycles. A drawing in the square grid is an injection taking edges to unit horizontal or vertical segments. This certifies planarity without formalizing a topological definition.
* [ExceptionalMajority](HellyGap/ExceptionalMajority.lean) combines three approximate solutions. [ExceptionalDoubleLog](HellyGap/ExceptionalDoubleLog.lean) counts constraints using integer weights. [ExceptionalPacking](HellyGap/ExceptionalPacking.lean) accounts for the ratio of the order to the error budget.
* [Many](HellyGap/Many.lean) constructs graphs where the exceptional ball must be larger. [ManyOrder](HellyGap/ManyOrder.lean) rules out every fixed bound on the number of balls tested. [Power](HellyGap/Power.lean) and [SubGap](HellyGap/SubGap.lean) transfer estimates under powers and subdivisions. [OrderLog](HellyGap/OrderLog.lean) proves the two bounds in Theorem 1.2 with constants $1/680$ and $832$.

The bounds on maxima are expressed as universal inequalities and existential witnesses. The construction with several marked levels per group, the isometry into a product of paths, the VC dimension argument and the excluded-minor corollary have written proofs in the paper.

## Checks

The [verifier](verify.py) rebuilds from source in a temporary directory, checks named declarations against the allowed standard axioms and replays each module separately with Lean's `leanchecker`. See the [log](lean-check.log) and the [finite tests](../../../computational/021-helly-gap/). The formal proofs do not invoke the Python tests.
