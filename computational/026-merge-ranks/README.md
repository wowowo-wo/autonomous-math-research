# Decoding selected merge times

Run `python3 check.py` with Python 3.10 or later. The checks use only the
standard library and integer arithmetic.

```text
OK graphs=1024 partitions=877 ambiguous=13 separated=14 factor_squared=2
```

## Input and output

`decode(n, k, ranks, table)` uses labels from 0 through `n-1`. For each
increasing tuple `S` of `k` labels, `table[S][u]` gives the first time the
threshold graph on `S` has at most `u` components. Ties count at their
reported time. The decoder assumes exact observations from a metric.

The ranks must lie between 1 and `k-1` and include 1, 2 and `k-1`.
The decoder requires `k >= 3`, `n >= 2*k-1` and, for every consecutive
pair of ranks `u < v` with `u >= 2`,

```text
n >= 2*k - 1 + (v - 2*u) * floor((k - 3)/(u - 1)).
```

At each reported time, the decoder recovers comparisons on sets of size
`k+1` by counting positive deletions. It excludes candidate edges using
independent samples, increases in component count and the unions of
positive extensions in Construction 3.1. No input distances enter these
tests. For fixed `k`, each threshold uses polynomially many operations
on samples, enlargements, subsets of size `k-2` and pairs. The number of
thresholds is at most the number of table entries.

The two returned matrices are the first inclusion times `first` and their
shortest path distances `length`. For a general metric, the estimate is
`rho = sqrt(2) * length`. Keeping the multiplier symbolic makes the checks
exact. For ultrametric inputs, use `first` directly for exact recovery.

## Verification

The script generates observations from minimum spanning trees. A separate
flood fill checks every component comparison on sets of sizes `k` and
`k+1` at every distinct input distance, including zero. It verifies that
the reconstructed graph contains every true edge and that every added
edge joins vertices with a common neighbor. Both returned distances lie
between `d/2` and `d`, where `d` is the original distance. The script checks
the triangle inequality after shortest paths and verifies the factor
bound by comparing `rho² = 2 * length²` with `d²/2` and `2 * d²`.

* All 1,024 graphs on five labels give metrics with distance 1 on edges
  and 2 on nonedges. Both ranks on triples are observed.
* All 877 partitions of seven labels give distinct tables on four-element
  samples. The decoder recovers the distances 1 within parts and 9 between
  parts exactly.
* For `k = 6` and ranks `{1, 2, 5}`, the gap from 2 to 5 raises the minimum
  size from 11 to 14. At 13 labels, exchanging labels 0 and 2 between the
  first two parts of sizes `2, 2, 3, 3, 3` changes their relations with
  label 1 but leaves all 1,716 rows identical. Adding label 13 to the
  first part in both examples changes the rank-2 comparison on
  `(0, 1, 4, 5, 6, 13)`. Both extended partitions are recovered exactly.
  A separate example with two isolated labels and three four-vertex
  cliques needs the third exclusion test to separate the isolated pair.
* Nine points on a line use ranks `{1, 2, 4}` on five-element samples.
  The first inclusion time of pair `(0, 3)` is 3, while a path through
  label 1 has length 2. A four-level ultrametric on nine labels checks
  exact recovery across several thresholds.
* Changing one distance in the unit equilateral metric to 2 leaves all
  triple observations unchanged. The common estimate has square 2 on
  that pair. It attains both sides of the factor bound, and any common
  estimate within a factor `K` would require `2/K <= K`.
