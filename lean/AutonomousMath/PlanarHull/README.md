# Injective Hulls of Subdivided Grids with Flat Asymptotic Cones

[Paper 037](../../../preprints/037-grid-hulls/) · [Declarations](../../CONTENTS.md#037--injective-hulls-of-subdivided-grids-with-flat-asymptotic-cones) · [Replay log](lean-check.log)

## Main statements

[UnitGraph.lean](PlanarHull/UnitGraph.lean) contains the combined theorem `Subdivision.unit_graph`. It uses all vertices of the unit-edge subdivision. The graph cones are isometric to the plane with the maximum metric. The hull admits all finite metric spaces. At grid centers a cone of the hull has continuum many points at distance two from each other on its unit sphere. A second choice of centers works for all separable spaces. Both choices work for every free ultrafilter.

[Subdivision.lean](PlanarHull/Subdivision.lean) compares the two path metrics. [LocalInjective.lean](PlanarHull/LocalInjective.lean) proves injectivity and rigidity of the extremal function model for nonempty spaces. [Realization.lean](PlanarHull/Realization.lean) extends an entire family of prescribed profiles. [Signed.lean](PlanarHull/Signed.lean) recenters these profiles to get the full diameter. [Universal.lean](PlanarHull/Universal.lean) uses growing finite boxes and proves the supremum distance identity for bounded sequences.

## The ball comparison

[BallLimit.lean](PlanarHull/BallLimit.lean) proves the normalized limit one by comparing finite covers with equilateral sets. The distance is the infimum of upper bounds on half the distortion of correspondences. [SquareFit.lean](PlanarHull/SquareFit.lean) proves convergence to the square for any sequence of original centers and positive integer radii tending through the integers. The formal proof gives the unscaled bound $9+3\omega(2n)$.

The formal proofs use bands of width $(2n)^2$ for the equilateral sets and centers of boxes of side $2n^2$ for universality. The paper also gives a two-column construction fixing the graph plane, a dimension argument and a result for prescribed observation radii. These are outside the package.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 037 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
