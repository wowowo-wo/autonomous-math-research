# Uniform Lipschitz Bounds for Clone-Robust Weights in Metric Spaces

[Paper 035](../../../preprints/035-clone-weights/) · [Declarations](../../CONTENTS.md#035--uniform-lipschitz-bounds-for-clone-robust-weights-in-metric-spaces) · [Replay log](lean-check.log)

## What the proofs cover

[Basic.lean](RobustWeights/Basic.lean) uses pseudometrics on labels. Connectivity is expressed by cuts. [Stop.lean](RobustWeights/Stop.lean) gives the first threshold at which a component diameter plus the threshold reaches the budget. [Capacity.lean](RobustWeights/Capacity.lean) and [WindowBasic.lean](RobustWeights/WindowBasic.lean) justify the interval with the prescribed total mass.

[Weights.lean](RobustWeights/Weights.lean) proves positivity, normalization, isometry invariance, fairness and the perturbation estimate. [Floor.lean](RobustWeights/Floor.lean) gives the quantitative probability bound. [Ambient.lean](RobustWeights/Ambient.lean) treats matched samples and exact replicas. [Alone.lean](RobustWeights/Alone.lean) and [Locality.lean](RobustWeights/Locality.lean) give all three insertion estimates in Theorem 1.1. An expansion keeps a copy of the old set and assigns each new label a center.

[QueryMetric.lean](RobustWeights/QueryMetric.lean) specifies the weaker assumptions used in Theorem 5.2. Locality only concerns restoring a last label. [Sample.lean](RobustWeights/Sample.lean) instantiates this interface. [QueryRun.lean](RobustWeights/QueryRun.lean) and [Query.lean](RobustWeights/Query.lean) cover adaptive deterministic and randomized algorithms. Nontermination has infinite cost. The success events must be measurable. Each coordinate may use either tolerance.

Sharpness, comparisons of locality, the arithmetic and bit bounds and the computation of the rule from a minimum spanning tree are in the text.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 035 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
