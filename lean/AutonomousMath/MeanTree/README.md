# A Sharp Square Root Bound for Average Hyperbolicity

[Paper 030](../../../preprints/030-average-hyperbolicity/) · [Declarations](../../CONTENTS.md#030--a-sharp-square-root-bound-for-average-hyperbolicity) · [Replay log](lean-check.log)

## Theorems

The inputs in [Basic.lean](MeanTree/Basic.lean) are real tables on arbitrary finite types. A probability vector can have zero entries. The three ordered arguments in `defect` are sampled with replacement in `Hyp`. The input diagonal is arbitrary.

* **Theorem 1.1.** [Cap.lean](MeanTree/Cap.lean) proves `fit_cells` and the choice of the integer parameter. [Bounds.lean](MeanTree/Bounds.lean) proves `fit_sqrt`, including the case of zero defect. [Encoding.lean](MeanTree/Encoding.lean) proves `prescribed` when the input diagonal dominates each row. The separate theorem `fit_hierarchy` encodes a hierarchy using at most $4k-1$ marked clusters. [Hierarchy.lean](MeanTree/Hierarchy.lean) defines the nesting and maximum height conditions. A root at zero can be added in the written construction.
* **Theorem 1.3.** [Bounds.lean](MeanTree/Bounds.lean) gives `ultrametric`, `rooted` and `four_point`. The output for tree approximation is a pseudometric satisfying the four-point inequality. It agrees with all distances to the chosen root. [MetricCore.lean](MeanTree/MetricCore.lean) defines the averaged gaps and their factors.
* **Lower bounds.** [Sharp.lean](MeanTree/Sharp.lean) attains the square root on a matching. [SharpLevels.lean](MeanTree/SharpLevels.lean) bounds the error of tables with few values in each row even for zero input defect. [SharpMetric.lean](MeanTree/SharpMetric.lean) proves the sharpness example for both metric problems, including exact formulas for the mean gaps and optimal losses.
* **Linear estimates.** [Linear.lean](MeanTree/Linear.lean) uses ordered sums with weights bounded below by $1/K$. The choice of unit weights and $K=1$ gives the estimates in Corollary 3.2 and equation (6.3) after counting orientations. [SharpLinear.lean](MeanTree/SharpLinear.lean) gives the obstructions on a triangle and a four-cycle. [MetricCuts.lean](MeanTree/MetricCuts.lean) writes the output distances as sums over separating clusters.

## Proof structure

[Match.lean](MeanTree/Match.lean) and [Sample.lean](MeanTree/Sample.lean) use distinct occurrences of random samples to control distances between rows. [Partition.lean](MeanTree/Partition.lean) produces heavy cells. [Fit.lean](MeanTree/Fit.lean) proves the weighted merge inequality for constant diagonal. [Replace.lean](MeanTree/Replace.lean) estimates the cost of sampling two representatives per cell. [Clip.lean](MeanTree/Clip.lean) and [Over.lean](MeanTree/Over.lean) control the cost of restoring the sampled diagonal. [Selection.lean](MeanTree/Selection.lean) chooses representatives with small total error.

The realization as a weighted graph, the measurable assertion of Theorem 1.2, the separation of tree marks and the computational complexity have written proofs. Lean proves finite existence statements over the reals.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 030 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
