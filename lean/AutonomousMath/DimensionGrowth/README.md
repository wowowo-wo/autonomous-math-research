# Colored and Uncolored Dimension Growth on Graphs of Maximum Degree Three

[Research note 019](../../../preprints/019-dimension-growth/) · Lean 4.36.0 · Mathlib v4.36.0

## Reading the statements

* [Space](DimensionGrowth/Space.lean) defines a bounded coloring using the reflexive transitive closure of steps between identically colored points at distance at most $r$. [Families](DimensionGrowth/Families.lean) proves equivalence with a cover by separated families. Distinct members in one family have every cross-distance strictly greater than $r$.
* [Balls](DimensionGrowth/Balls.lean) distinguishes a cover containing each closed ball with pointwise multiplicity at most $N$ from a cover with at most $N$ members meeting each ball. Enlarging the latter increases the diameter bound by at most twice the radius.
* [Threshold](DimensionGrowth/Threshold.lean) and [Factor](DimensionGrowth/Factor.lean) prove the conversion at the exact factor. The converse uses a space with finite balls. The theorem [exact_growth](DimensionGrowth/Factor.lean#L51) computes both minima and the coloring function at every positive scale on that space. [FiniteWitness](DimensionGrowth/FiniteWitness.lean) changes the order of quantifiers. At radius one no fixed palette size and diameter bound work on all finite inputs below the threshold, even with input mesh bounded by four times the ball radius.
* [Metric](DimensionGrowth/Metric.lean) uses word length minus longest common contiguous substring length inside each block. [Height](DimensionGrowth/Height.lean) extracts long monochromatic runs. [Cover](DimensionGrowth/Cover.lean) partitions words by their middle portions.
* [Dydak](DimensionGrowth/Dydak.lean) proves the exact density threshold for a counterexample among large-scale weakly paracompact spaces with an infinite palette. It is the supremum of the finite power towers beginning at the palette cardinal. The counterexample for finite palettes has finite balls.
* [LocalUpper](DimensionGrowth/LocalUpper.lean) proves that the output color is determined by the rooted local view. [LocalLower](DimensionGrowth/LocalLower.lean) gives the obstruction on oriented cycles with distinct identifiers. The formal model uses agreement of local views.

Theorem 1.2 on a single connected graph of maximum degree three is outside this library. Neither the finite witnesses nor the finite-ball space assert that degree bound.

## Rebuild

From this directory with the pinned toolchain on PATH, run

```sh
lake exe cache get
lake build DimensionGrowth
python3 verify.py "$(command -v lean)"
```

Import `DimensionGrowth.Main` for the entire library. The [verifier](verify.py) compiles the sources in an empty directory, audits the selected declarations and replays each module in its own Lean kernel process. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. Set `PROOF_JOBS=1` to run serially. See the [log](lean-check.log) and [repository instructions](../../../REPRODUCING.md#mathlib) for sharing a Mathlib cache and checking the file hashes.
