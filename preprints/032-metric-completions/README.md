# Stability of Metric Completions from Interval Data

Ryo Fukano · 032 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/CompletionSets/) · [Finite checks](../../computational/032-metric-completions/) · [日本語](../../research_notes/032-metric-completions/)

If we observe one side of a triangle to have length one, either of the other sides can be arbitrarily short. They cannot both be short. Does comparing the possible lengths one pair at a time suffice to compare all completions?

**Theorem 1.1.** For each pair of labels take the infimum and the supremum of its distances in a family of metric completions. The Hausdorff distance in the sup norm between two such families equals the largest change in these two tables, using a supremum for infinite sets. We assume pointwise finite upper envelopes. A greatest nearest completion exists at finite distance, and the sharp Lipschitz constant of this choice is two.

**Theorem 1.2.** Changing the readings on a finite graph by at most one can move the family by the length of a longest induced path for exact measurements, or of a longest simple path for interval measurements. Both bounds are sharp. For mixed data, add the edge errors along a simple observed path with no exact chord and take the supremum over paths.

**Theorems 3.1 and 5.1.** Coordinatewise comparison works universally for positive weights precisely when each pair weight is the sum of two nonnegative vertex allowances and the weights are bounded away from zero. A minimax estimate can satisfy all observations at no extra cost in the unweighted sup norm.

Lean includes the error tests for metrics, simultaneous budgets, optimal estimates and comparison along a fixed correspondence. See the [formal statements](../../lean/CONTENTS.md#032--stability-of-metric-completions-from-interval-data). The paper also treats pseudometrics and the metric obtained by minimizing over correspondences.

OpenAI Codex carried out the research, writing and checks under the author's direction. The proofs and their correspondence to the manuscript have not been verified by a human. No peer review or priority determination is claimed.
