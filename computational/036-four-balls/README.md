# Four balls and cubic grids

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script uses only the standard library. All distances and comparisons are exact. These finite tests illustrate the scalar formula and the grid construction. The asymptotic dichotomy requires the proof in the paper.

## An independent calculation in the continuous sum norm

Choose four distinct centers among the eight vertices of $\{0,2\}^3$. Enumerate their compatible integer radii from 0 to 6. To compute the error in ambient $\ell_1^3$, use the linear isometry

$$
(x,y,z)\longmapsto(x+y+z,\ x-y-z,\ -x+y-z,\ -x-y+z)
$$

onto the sum-zero hyperplane in $\ell_\infty^4$. Its rows and their negatives give all eight sign patterns. Write $[l_i,u_i]$ for the intersection of the four coordinate intervals in coordinate $i$. Compatibility makes each interval nonempty. The box meets the hyperplane exactly when $\sum_i l_i\le0\le\sum_i u_i$. Enlarging every radius by $t$ moves the lower and upper sums by $-4t$ and $4t$. Thus four times the error is $\max(0,\sum_i l_i,-\sum_i u_i)$.

The program compares this result with $\max(0,L-\sum_i r_i)$, using coordinatewise medians for the minimum distance sum $L$. For every choice of centers it also checks the midpoint radii of total $M$, the maximum sum of a pairing, and the refined radius bound using the smallest pair distance.

## Constructing grids from the pairing gap

The script searches the whole graph for each requested triple witness. It first checks the tripod condition for all triples of distinct vertices, then processes every four-element subset of two graphs.

- The three-dimensional integer grid $\{0,1,2\}^3$ has the sum metric.
- The Cartesian product $K_{2,3}\mathbin{\square}K_2\mathbin{\square}K_2$ has triples with more than one median. The search uses the first admissible witness in vertex order.

For each quadruple the program finds $L$ by exhaustive minimization and computes $s=(L-M)/2$. For $s>0$ it performs the three tripod updates, constructs the shared points and the four corners, and verifies the lower sum bound $6s$ at **every** graph vertex. It then constructs the grid one level at a time from three-ball tests. Every pair of grid points is checked for distance preservation. The counts in the output refer to starting quadruples. A zero denotes a vanishing gap.

A separate test uses the even corners of $\{0,\ldots,12\}^3$ and allows error $h=1/2$. Here $L=72$, $M=48$ and $s=(L-M)/2-3h=21/2$. Doubling all distances keeps the three subdivisions of each side integral. Some triple tests genuinely require positive error. In the grid construction, among admissible witnesses the search favors points closest to the four requested corner distances. The script checks the intermediate inequalities, the ambient sum bound $6s-16h$ and all final pairwise errors.

## Why the ambient radius matters

For sides 2, 4 and 8 the program embeds the whole grid into sup four-space by its distances to the four even corners. It checks all distances and verifies that the four coordinates sum to six times the side length $s$. The grid center realizes radius $3s/2$ for the corners. Adding the single point $(s,s,s,s)$ in sup four-space lowers their radius to $s$ while preserving all grid distances. This exhibits both radius ratios on the same embedded configuration.

## Expected output

```text
Continuous sum norm: 71864 compatible systems, 102 positive errors.
27 vertices, counts by extracted side: {0: 16864, 1: 684, 2: 2}.
20 vertices, counts by extracted side: {0: 4561, 1: 284}.
Half-step error: extracted scale 21/2, largest grid error 3.
Even corners: radius / diameter 3/4 in the grid and 1/2 with one extra center.
```
