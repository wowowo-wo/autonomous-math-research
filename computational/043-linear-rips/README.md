# Exact pivot and triangle checks

Run in this directory using Python 3.9 or newer. No dependencies beyond the standard library are required.

```sh
python3 -B test_pivot.py
python3 -B -O test_pivot.py
```

The unittest checks run with optimization enabled. All arithmetic is integer or rational.

## Scores, promotion and weights

Each case fixes a vector of integer biases d, block length M, tolerance k and number of blocks Q. The score at coordinate i is aᵢ+dᵢ. The test enumerates the entire box of heights from 0 through MQ−1 and counts all scores at distance **at most** k below the maximum. For every h from 0 to n+1 it sums weights where that count is **strictly greater** than h. It checks the pivot bound with p=8(k+1)/M, including p<1, p=1 and p>1.

The weight is the product of 2 raised to minus the integer quotient of each height by M. Multiplying by 2^(nQ) gives integer weights even on the enlarged box ending at MQ+M−1. Both enumerated totals are checked against exact product formulas and the enlarged mass against twice the original. A separate enumeration checks weight comparisons under decreases as well as increases of at most M. It uses the smallest admissible changed set, giving the strongest bound.

For 0<h<n the test enumerates every eligible h-subset S of near coordinates leaving at least one unpromoted maximizer. It raises each selected height independently by a multiple of k+1, with multiplier from 1 through B=floor(M/(k+1)). It checks strict separation, the enlarged height limit, the factor 2^h in the weight comparison and absence of collisions at fixed h. The decoder takes the h highest promoted scores. The largest remaining score is the original maximum. Dividing each selected score's excess over this maximum by k+1 and rounding up recovers its multiplier, even with ties. The decoder receives neither the original heights nor the selected set.

For the amplification sum only the first eligible S per height vector contributes. The test checks exactly B^h copies in weighted mass and compares their promoted mass with the whole enlarged box. For h=0 promotion is the identity, and for h≥n the tail is empty.

With two zero biases, M=2, Q=3 and k=0, the total weight is 49/4 and the tie weight is 21/8. With M=16, Q=3 and k=1, biases (0,−48) give just one height vector within the tolerance for both coordinates. Its weight is 1/4. Changing the second bias to −49 makes the event empty. Other examples include three and four simultaneous maximizers, signed biases, and nonintegral M/(k+1).

## Projected balls and the triangle

The three labels are ordered z < x < y. The close pair xy has distance 1, and z is at distance 2 from both. The first partition is discrete and the second merges all three points. At scale 1 the closed balls generate the edge xy. At scale 2 the active complex consists only of z. Neither the old filtration nor the new active complex contains xyz. The union of xy with its projected image supplies that triangle, including all its faces. The test checks composition of projections, the projected-face inclusions, the unique generating old face and all seven nonempty final faces. It repeats the example with the second distance changed to 4096.

These are finite examples. The tests do not prove the general inequalities, construct a full random hierarchy, or verify an asymptotic filtration-size guarantee.

## Filtration and cycle examples

Run in this directory with the Python standard library.

```sh
python3 -B test_filtration.py
python3 -B -O test_filtration.py
```

The filtration test enumerates all nonempty subsets of five finite line metrics, with prescribed nested projections. It forms projected closed balls, the active complex, every cylinder face, the accumulated filtration F and the inverse-image complex H. The respective final F counts are 1, 7, 7, 11 and 5. The union over times and the sum of first appearances both give these totals, which are compared with 104 times the vertex count. The checks include face closure, monotonicity, both projection identities, F inside H, the return map from H to F and the union of consecutive images of every face. In the six-point example the last representative of vertex 5 is 0 but edge {0,5} is absent. This shows why the chain of contiguous maps matters.

All time checks use rational arithmetic. Write D = 8192 ceil(log₂(4n)), c² = 2(2D+2) and u = 2t/c. In the u variable the two comparison radii are u/2 and (2D+2)u. Rips membership changes at the diameter of a face, and intrinsic Čech membership at the minimum over input centers of the maximum distance to the face. The test includes all event times and all times at which either comparison radius meets either threshold. It checks these closed boundaries, one point per intervening interval and the two exterior regions. The complexes are constant between consecutive boundaries. Comparisons with the metric complexes use nonnegative times only. Cases include an empty event list, simultaneous replacements, fractional distances, strict upward rounding and a block attaining the diameter allowance at its first event.

The lower examples use integer labels on cycles. The spanning path has zero labels and the closing edge has label 1 in the forward direction. The test enumerates reachable endpoint and label pairs, including reversed routes. In the four-cycle two radius-one intrinsic Čech triangles force incompatible labels on their common diagonal. In the six-cycle the Rips triangle on alternate vertices at scale two has period 1. For cycles of lengths eight and nine, all triangles of diameter at most two have additive shortest-arc labels.

In the max product of these last two cycles each square is split into two ordered triangles, with orientation signs for wrap edges. The integer boundary cancels. Multiplying the first coordinate label of the first edge by the second coordinate label of the second edge gives a cochain whose coboundary vanishes on every ordered tetrahedron in a radius-one intrinsic ball, using lexicographic vertex order. The two shuffle sums are 1 and 0. These finite computations test the proposed cycle mechanism. They do not verify the general lower bound, the random choice of partitions or geometric realization.
