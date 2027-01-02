# Growth and uniqueness of visual boundaries of injective metric spaces

The three main statements of the paper are formalized. The definitions below specify the conventions and the differences between the mathematical and formal proofs. Several additional statements in the body of the paper are outside this verification.

## Main declarations

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 | [Bic.Rank.growth_closure](Bic/Identity.lean) | The identity extends to a uniform equivalence of the visual closures for any two consistent conical bicombings and any two basepoints. The continuous extension is unique. |
| Theorem 1.2 | [Bic.critical_visual_boundaries](Bic/VisualMetric.lean) | One proper hyperconvex space with critical growth, two reversible choices, a singleton boundary and a boundary homeomorphic and isometric for the integral distance to the compact hyperconvex unit sphere, which contains a closed copy of the Hilbert cube. |
| Theorem 1.3 | [Bic.Rank.boundary_invariance](Bic/Invariance.lean) | Under either hypothesis on one side, a rough isometry induces a uniform equivalence on boundaries. The extension is continuous at each boundary point, is characterized there by sublinear tracking, and preserves the asymptotic ray distance. |

The word injective is represented throughout by the equivalent closed ball intersection property, [Hyperconvex](Bic/CompatibleBalls.lean) or [Hyper](Bic/Basic.lean). The equivalence with the nonexpansive extension definition is a classical result of Aronszajn and Panitchpakdi. Completeness from the ball property is proved in [Identity](Bic/Identity.lean). The logarithm in the packing bounds is natural. [PackingGrowth](Bic/Identity.lean) tests all finite sets of separation at least one in a closed ball at each sufficiently large real radius. This avoids taking the logarithm of a possibly infinite supremum. The exponent is taken nonnegative without loss for the power bound.

[Comb](Bic/Bicombing.lean) implements the oriented, consistent, conical choice. Its radial system stores the stopped segments from one basepoint. A [visual profile](Bic/Visual.lean) is a family of points indexed by real time, constant before zero, compatible under truncation. The profile space equals the closure of the stopped segments. Its topology is induced by all time evaluations. The estimate `earlier` controls every earlier time by twice the distance at any single later time, so this also gives convergence uniform on bounded intervals. Infinite profiles are exactly the complement of the space of stopped segments. [BasedPaths](Bic/BasedPaths.lean) identifies them with based rays in the example.

The hypothesis [Controlled](Bic/Invariance.lean) permits higher rank hyperbolicity or the ball property with a packing bound on equilateral sets of side at least one, indexed by binary strings. The rank parameter in [JL](Bic/Matching.lean) counts pairs, so rank n corresponds to n+1 pairs. The definition allows zero rank, a stronger condition than needed for the application. [Rough](Bic/RoughMap.lean) means bounded additive distortion and uniformly dense image. A common bound can be enlarged as necessary. Uniformity of the boundary map uses the time evaluations. The [asymptotic distance](Bic/RayDistance.lean) is a separate invariant.

## Reading the proof

- [Fifth](Bic/Fifth.lean) gives the fifth-power estimate or isolated matched pairs, with constant 2^76 times the square of the rank. The Lean statement is pointwise in the chord excess and uses [RoughTest](Bic/Approximate.lean), which imposes the midpoint inequality against every fixed point on each path. Theorem 2.1 in the paper needs it only against points on the other path. All formal applications satisfy the stronger condition. The supremum version for the weaker hypotheses is a paper result.
- [FindTouch](Bic/FindTouch.lean), [DenseGrid](Bic/DenseGrid.lean) and [ChooseScale](Bic/ChooseScale.lean) sample parallel diagonals, telescope second differences, and choose the first effective dyadic scale. [Mixed](Bic/Mixed.lean) uses two later contacts with potentially unequal shifts. [Ordered](Bic/Ordered.lean) constructs all weights by eliminating rows and columns in reverse order. The count is completed in [CountScale](Bic/CountScale.lean). The formal grid uses nonnegative offsets and slopes.
- [Block.vertices](Bic/Equilateral.lean) realizes equilateral sets in the same ball as the matched pairs. [LocalPacking](Bic/LocalPacking.lean) and [PackingPower](Bic/PackingPower.lean) give the corresponding bounds. The variable-scale series in Corollary 3.1, the full cube filling for general pairs and the simultaneous converse estimates for many cube dimensions are outside the Lean proof.
- [PowerEndpoint](Bic/PowerEndpoint.lean) sums power bounds on prefixes. [PackingTracks](Bic/PackingTracks.lean) proves tracking at the earlier time, uniformly in the final length. [ExtendVisual](Bic/ExtendVisual.lean), [SparseBoundary](Bic/SparseBoundary.lean), [ContinuityAtInfinity](Bic/ContinuityAtInfinity.lean) and [Invariance](Bic/Invariance.lean) pass to visual closures and boundaries, including the case of a discontinuous rough isometry.
- [ProperBoundary](Bic/ProperBoundary.lean) constructs the two radial behaviors on a proper tight extension of the sector. [Critical](Bic/Critical.lean) adds both packing estimates on that same space. The auxiliary theorem `critical_switch` lists the quadratic choice first. [HilbertCube](Bic/HilbertCube.lean), [SphereBoundary](Bic/SphereBoundary.lean) and [VisualMetric](Bic/VisualMetric.lean) prove the topological and integral metric statements. The final theorem uses the order of the paper.
- The [upper bound](Bic/ArcPacking.lean) samples the two relevant arcs of the dual ellipse by horizontal coordinate. After rounding the support data, adding a linear correction to the first differences makes them strictly increasing. They can be recorded as a subset of a bounded integer interval. The [lower bound](Bic/SectorGap.lean) applies the fifth-power estimate to the linear and quadratic paths at a common midpoint. These proofs differ from the equally spaced angles and explicit lower packing in the paper.

## Additional results

[Tracking](Bic/Tracking.lean) bounds the cube of the rank-two excess by 524288 times the hyperbolicity parameter times the squared distance to the nearer endpoint. [Sharp](Bic/Sharp.lean) gives compact examples of length N³ with midpoint separation N²/4 for fixed parameter 3/4. The uniform length exponent 2/3 is therefore optimal at rank two. No optimality in higher rank is claimed. [Endpoint](Bic/Endpoint.lean) supplies an alternative finite-rank proof by iteratively adjoining pairs of smaller slack.

## Verification

Run with Lean 4.36.0, its matching leanchecker and the pinned Mathlib packages.

```sh
# From the repository root, run python3 verify.py 046 --quick first.
lake exe cache get
python3 verify.py
```

To reuse a prepared package directory set RESEARCH_PACKAGES to its absolute path. PROOF_JOBS controls parallelism. The verifier rebuilds the local modules in a temporary directory, checks the axiom dependencies of all local theorem constants and runs kernel replay. The permitted axioms are propext, Classical.choice and Quot.sound. See [selected declarations](targets.json) and [verification log](lean-check.log).
