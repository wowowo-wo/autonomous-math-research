# Exact checks for two additive products

Run `python3 check.py` in this directory. The script uses only Python's standard library and computes with integers and rational numbers. A failed check raises an exception.

For a proposed value b, the Doss margin is the infimum over test points z of the mean distance from the atoms to z minus the distance from b to z. A nonnegative margin means all Doss inequalities hold. In an additive product the two test coordinates vary independently, so the margins add. Both examples use a tripod with center o and three unit branches ending at leaves L0, L1, L2. For a law on the leaves and target o the difference is affine on each branch. Testing o and all three leaves suffices.

## A prescribed value outside the marginal Doss set

Pair the points (−1, 0), (0, 0), (1, 0) in the plane with L0, L1, L2 in that order. Give each pair mass 1/3. The plane uses the sum of absolute coordinate differences. For the proposed value ((0, 1/3), o), each real coordinate contributes a piecewise affine difference that is constant beyond the extreme knots. Testing the atoms and proposed coordinate gives the exact minimum. The plane margin is −1/3 and the tripod margin is 1/3. Their sum is zero.

## Two prescriptions with the same first marginal

Use the rectangle [−1, 1] × [−1/2, 1/2] with maximum coordinate distance. Write A = (−1, 0) and B = (1, 0). Law i gives mass 1/2 each to (A, L0) and (B, Li) for i = 1, 2. Prescribe ((0, 1/2), o) for law 1 and ((0, −1/2), o) for law 2.

The mean distance to A and B is at least half their separation by the triangle inequality. Each proposed first coordinate is at distance at most one from every corner, hence from the whole rectangle by convexity. Equality holds at A. Both marginal margins are zero for each law.

The two bijections between the supports have costs 1 and 4. Every coupling is a convex combination of those matchings because all row and column sums are 1/2. The distance function to (B, L2) is 1-Lipschitz and its integrals differ by 1. Thus both the transport cost and its dual equal the distance between the proposed values.

## Scope

The script checks finite arithmetic. The reductions to finitely many tests use the arguments above. Individual realizability uses the paper's prescription theorem. Joint impossibility uses its rigidity result for two-point laws, which forces equal first outputs for this common first marginal. The script verifies that the proposed first outputs differ. It does not construct a global barycenter or prove either general theorem.
