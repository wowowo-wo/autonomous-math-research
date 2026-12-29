# HubLabels

The [paper](../../../preprints/023-component-search/paper.pdf) studies search orders and weighted treedepth. This package names the visited vertices `hubs` after the canonical labels of a vertex order. See the [theorem index](../../CONTENTS.md), [Lean 4.36.0 setup](../../../REPRODUCING.md#mathlib) and [kernel log](lean-check.log). Run `python3 verify.py 023 --lean /path/to/lean` from the repository root.

## Search costs

[Region](HubLabels/Region.lean) defines a route as a finite walk inside an allowed vertex set. For target $x$ and region $U$, the row contains $v$ when $x$ can reach $v$ inside $U$ using only vertices of rank at least that of $v$. Smaller ranks are queried first. [Forest](HubLabels/Forest.lean) describes an elimination forest by its ancestor sets. These include the vertex itself, define a partial order with totally ordered ancestors and make the ends of each edge comparable. The equivalence in `forest_iff` holds for every depth bound.

[Search](HubLabels/Search.lean) proves `component_search` for finite simple graphs, positive real query costs and any finite distribution. Input priority maps may tie. The output has distinct ranks. [Prefix](HubLabels/Prefix.lean) counts partial prices. [Cut](HubLabels/Cut.lean) and [Round](HubLabels/Round.lean) use submodularity of the minimum price of separating source and sink sets. [Retain](HubLabels/Retain.lean), [Scale](HubLabels/Scale.lean) and [Scales](HubLabels/Scales.lean) control the change in costs after each cut. The number of doublings is bounded independently of whether a cut is empty. [Join](HubLabels/Join.lean) combines orders on disjoint components.

## Approximating the maximum

[Weights](HubLabels/Weights.lean) records each reply and tests it against the current weights before updating. Lists are in reverse chronological order. [Depth](HubLabels/Depth.lean) proves the average bound for every successful transcript. The theorem `round_transcript` in [Search](HubLabels/Search.lean) obtains both the pointwise and worst-target guarantees for the same output order.

[Separator](HubLabels/Separator.lean) defines a recursive split certificate. Each split compares against every balanced deletion, using the ratio bound with denominators cleared. Disconnected sides can be split at zero cost. [Potential](HubLabels/Potential.lean) caps each vertex's contribution by twice its descendant weight in the comparison order. [Charge](HubLabels/Charge.lean) converts the resulting certificate at each query to the oracle comparison, and proves `separator_transfer` for the whole transcript.

The library proves guarantees for orders and certificates. The operational query model, construction of the certificates in polynomial time, the randomized separator theorem, bit complexity and success probabilities are treated in the paper. The [finite checks](../../../computational/023-component-search/) do not supply any premises to Lean.
