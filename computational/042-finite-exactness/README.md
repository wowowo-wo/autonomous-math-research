# Finite examples for probability rows

Run `python3 examples.py` in this directory with Python 3.9 or later. Only the standard library is required. Assertions must be enabled. All distances are integers and all probabilities use exact fractions. Total variation (TV) is half the sum of absolute coordinate differences.

## Support radii

The threshold graph has hooks H₀ through H₄ forming a clique. Leaf Lᵢ is adjacent to Hⱼ exactly when i ≤ j. Distinct nonadjacent points have distance two. The script checks the triangle inequality and all 1,024 subsets. On each subset the highest available hook serves as the center for itself and its neighbors. Every remaining point serves itself. These Dirac rows have radius at most one and agree on all pairs at distance at most one.

For each full prefix ending at index j, adding Lⱼ₊₁ excludes every former common center of that prefix. The new hook Hⱼ₊₁ supplies a replacement when the prefix grows by a full level. Each finite prefix therefore still admits zero error. This calculation illustrates the moving centers in the sharpness example. It cannot establish the countably infinite obstruction at radius below two and TV below one.

The star checks the reverse direction. At comparison scale two, all rows must coincide for zero error. With the center available, its Dirac row works at radius one. On the three leaves with their inherited metric, each leaf has only itself within radius one. No probability row can be supported in the intersection of these three singletons. A common Dirac row works again at radius two.

## Probability calculations

The grid consists of the 45 probability rows on three points with weights in multiples of 1/8.

* **Trimming.** For every retained set and every anchor, move the omitted mass to the anchor. The script checks normalization, support and the TV bound by the omitted mass.
* **Atomization.** Order the three two-point subsets in each of six ways. Assign each point to the first set containing it. Compare all ordered pairs of grid rows before and after applying this same assignment. The script checks that TV never increases.
* **Medians.** For every pair pₓ, pᵧ at TV at most 1/8, take x to be the first point. Vary the three coordinate values u over {0, 1, 3} and test candidate medians 0, 1, 2, 3 under pᵧ. Both closed tails must have mass at least 1/2. The tail on the far side of the median from uₓ has pₓ-mass at least 3/8. The tested inequality is

  `(3/8) |m − uₓ| ≤ Σ_z pₓ(z) |u_z − uₓ|`.

  With u = (0, 3, 0), pₓ = (5/8, 3/8, 0) and pᵧ = (1/2, 1/2, 0), every value in [0, 3] is a median. The endpoint 3 gives equality with both sides equal to 9/8.

These calculations test finite examples only. They do not verify compactness, recovery of mass from finitely additive charges on infinite sets, or the passage to arbitrary infinite metric spaces.
