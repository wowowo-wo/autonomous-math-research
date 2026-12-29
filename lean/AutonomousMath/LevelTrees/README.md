# Estimating Steiner Forest Costs from Minimum Spanning Trees

[Paper 031](../../../preprints/031-steiner-forests/) · [Declarations](../../CONTENTS.md#031--estimating-steiner-forest-costs-from-minimum-spanning-trees) · [Replay log](lean-check.log)

## Theorem 1.1

[Upper.lean](LevelTrees/Upper.lean) gives the estimates from lists of edge weights at the selected thresholds and the consequences for common named minimum spanning trees. The latter allow ties. The number of positive labels can be replaced by an upper bound. For the demand objective it is at most twice the number of demands. The factors in Lean are $2p+1$ for the label objective and $2p+3$ for the demand objective. Proposition 2.3 retains the sharper term $p/(p-1)$ in place of $2$ for demands.

[UpperBasic.lean](LevelTrees/UpperBasic.lean) represents connectivity by cuts. Edge sets use ordered pairs and a purchased edge can be traversed either way. [UpperForest.lean](LevelTrees/UpperForest.lean) proves that a minimizing forest exists. [UpperMST.lean](LevelTrees/UpperMST.lean) proves that capping edge weights preserves optimality. [UpperCharge.lean](LevelTrees/UpperCharge.lean) bounds the cost of the assembled network. [UpperJoin.lean](LevelTrees/UpperJoin.lean) uses tours and a geometric sum to bound its estimate from above.

[Lower.lean](LevelTrees/Lower.lean) proves `matching_gap` at every even size from 166024 on. [SmallGap.lean](LevelTrees/SmallGap.lean) gives `all_sizes_gap` for all sizes from 166024 on, with one point outside the matching at odd sizes. For both metrics the demand lengths agree and the unique weighted trees at positive thresholds agree up to edge orientation. The lower factors for the ratios are $p(n)/60$ and $p(n)/120$ at even sizes, and $p(n)/70$ and $p(n)/140$ for the uniform result. [RatioLog.lean](LevelTrees/RatioLog.lean) proves the asymptotic formula for $p$.

The construction uses cuts for the original tree and real functions constrained on the augmented graph. [Survive.lean](LevelTrees/Survive.lean) preserves both metrics on old points. [Iterate.lean](LevelTrees/Iterate.lean) iterates replacements and [Cost.lean](LevelTrees/Cost.lean) adjusts the cardinality. [Prices.lean](LevelTrees/Prices.lean) proves the two cost inequalities.

## Theorem 1.2

[UpperRobust.lean](LevelTrees/UpperRobust.lean) proves the factor $2p+4$ given relative errors at most $1/(4p+7)$ in the capped MST weights. The external estimator, the probability bound and running time have written arguments in the paper.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 031 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
