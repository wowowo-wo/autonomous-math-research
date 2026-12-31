# Finite checks for labeled metric estimates

Run `python3 check.py` in this directory with Python 3.9 or later. The script uses only the standard library, exact integers and fractions, and no random choices or input files. A successful run ends with `PASS: 1425 realization tests`. Counts include repeated matrices arising from different witness requests.

## What is checked

Each point is a pair (i,x) of a base vertex and a label. The script enumerates every permutation preserving the label metric d. For each ordered pair i,j it records **all** such permutations g for which every distance from (i,x) to (j,gx) is at most the base distance t = r(i,j). Each input realization must have at least one match for every pair and must restrict to d in each copy.

For fixed x,y let p and q be the minimum and maximum of d(gx,y). Across distinct copies the proposed lower and upper envelopes are L = max(0,p−t) and U = q+t. Within one copy both equal d. The script compares the largest U−L with the width formula computed at T = max r. Write A for this width and M for the largest d(gx,x).

* The unrestricted estimate uses A/2 + max(0,p−T) across copies and d within each copy. No matching test is imposed on that estimate.
* For each realization f the script takes R = max(A/2,M) and computes, entry by entry,

      core = max(f,p+t)
      cap = min(R+max(0,p−t), max(2R,p+2(R−T)))
      center = min(core,cap)

  It checks inclusion of the entire input match set in the output match set.

For both estimates it tests symmetry, strict positivity off the diagonal, zero diagonal, all triangle inequalities and every internal distance. For an estimate h it compares the maximum of h−L and U−h over all entries with the predicted radius, checking equality. This tests the error against the full envelope formulas, even when the inputs generated below sample only a small part of the feasible family.

For every unordered pair of distinct copies and every ordered pair of labels, the script constructs an upper witness by relabeling one copy of the additive product. For the lower witness it uses a minimizing relabeling, inserts an edge of length L if positive and 1/17 otherwise, and recomputes shortest distances by Floyd–Warshall. It checks the target entry and feasibility of each resulting matrix. A zero lower endpoint is an infimum. The single positive test length does not verify convergence to zero.

## Search and examples

* For two copies of two labels the script tries every D in {1,2,3,4} and t in {1,2,3}, where D is the label distance. For each pair it independently varies all four cross distances over the integers from 1 through D+t, reflecting them for symmetry. It retains exactly the metrics admitting a match. This includes multiple simultaneous matches and covers R below, equal to and above T. At D=4, t=1 the radii are 5/2 and 4. At D=1, t=3 both are 2.
* On the unit square cycle with D=4 the script also computes shortest distances after connecting corresponding labels on three sides and exchanging them on the fourth. It verifies that each side has only the prescribed matching. Their composition exchanges the two labels, so these choices cannot arise from a single labeling of each copy.
* The weighted base consists of the real points 0, 1/2 and 2. The reflected label set {0,1,5,6} has two orbits with p equal to 0 or 1. The scalene set {0,2,7} has only the identity isometry and includes p greater than T. A singleton tests the zero movement case. All distances are symmetric.

The integer grid is exhaustive only within its stated ranges. The other cases are selected constructions. These computations do not prove the envelopes, optimality, or the assertions for general real metrics. They do not check a formal proof or its correspondence to the article.

## Metric group examples

Run `python3 spheres.py` separately with Python 3.9 or later. It uses only the standard library and exact scaled integers. The final line should read `PASS: 6 metric group examples`. All checks in this script remain active with `python3 -O spheres.py`.

At t = 1/2 the script tests the sphere examples in dimensions 0 through 4 and the symmetric group on three letters with all transpositions as generators. The latter gives the complete bipartite graph on two parts of size three. The two layers use ε = 1/2, b = 4 and equally spaced tags from 0 to 1/4. The script enumerates the full isometry group, checks its multiplication and displacement distances, and counts faces by size over all nonempty subsets. For each clique it tests a bridge and its clamped image for metric and match conditions, checks the clamped error against the envelopes and verifies idempotence. These tests cover one scale and do not compute homotopy types.
