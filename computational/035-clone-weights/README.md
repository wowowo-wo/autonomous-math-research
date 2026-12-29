# Exact checks for single-linkage weights

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script uses integers and `fractions.Fraction` throughout. It needs no external packages or data.

## Computing the weights

The function `weights(d, alpha)` accepts a nonempty rational pseudometric matrix and a positive rational scale, given as integers or fractions. It returns the lower endpoint, upper endpoint and tuple of probabilities in matrix order. The input is assumed to satisfy the pseudometric axioms.

For example, two coincident labels at distance one from a third label give

```python
from check import weights

print(weights([[0, 0, 1], [0, 0, 1], [1, 1, 0]], 2))
```

Here $[B,T]=[0,1]$. The pair shares half the total mass, so the answer is $(1/4,1/4,1/2)$.

The algorithm uses Prim's algorithm on the complete distance matrix. It processes the tree edges in increasing order to find the first single-linkage time $\tau_{ij}$ of each pair. If two blocks merge at $s$, all pairs crossing that merge have $\tau_{ij}=s$. Taking the largest distance across the two blocks suffices to evaluate their contribution to

$$
T=\min_{i,j}\max\{\tau_{ij},\alpha-d_{ij}\}.
$$

The initial candidate $T=\alpha$ accounts for diagonal pairs. Each distinct pair crosses just one merge. Reversing the merges gives the component count $k(t)$ and locates the unique $B$ such that $\int_B^T k(t)\,dt=\alpha$. A final pass from the root to the leaves accumulates each label's share of every branch clipped to the window. Equal merge times give branches of length zero. The algorithm takes $O(n^2)$ arithmetic operations and comparisons.

The independent function `direct` computes all minimax path lengths by the Floyd–Warshall recurrence. It evaluates the minimum over all pairs, builds components at every threshold and integrates forward from zero, discarding the excess branch length before $B$. The program checks both endpoints and the full probability vector for exact equality.

## Finite tests

- Enumerate all 687 labeled pseudometrics on one through four labels with distances in $\{0,1,2,3\}$. Compare both implementations at $\alpha=1,7/2,5$ and check positivity, normalization and fairness. At $\alpha=5$ compare every two distinct inputs of a common size. For a maximum entry change $\eta$, each endpoint moves by at most $\eta$ and each weight by at most $2\eta/\alpha$.
- Run 100 line examples with random seed 3501. Move matched labels by at most $h$ and check the weight bound $4h/\alpha$. Insert exact duplicates, then perturb them by at most $h$. For a distant observer, check the coefficients 1 for a single insertion, 2 for a batch with one center and 3 for a batch with multiple centers.
- On four through twelve labels take $\alpha=n^2$ and the equilateral distance $\alpha$, optionally shortening one pair to one. Check that every answer within either allowed coordinate tolerance, $1/(10n)$ or ten percent of the weight, identifies exactly the shortened pair by thresholding below $9/(10n)$. This tests the separation step in the query argument for this rule.

## Examples approaching the bounds

**Fairness and matching.** For $k=2,5,20,60$, take the grid $0,1/k,\ldots,1$ and the point 2 at scale 3. The normalized weight difference between 1 and 2 is $(k-1)/(k+1)$. For matching use $\alpha=64k$, the point 0 and a translated grid starting at $32k-6$. Add $k$ points at distance $\alpha$ from every other label. Move 0 left by two and the grid right by two. The normalized change $\alpha|\Delta w|/2$ at the moving point is $4k/(k+2)$.

**Locality.** For $m=8,16,24$, set $\alpha=m$ and $h=1$. Take $0,r,r+1,\ldots,m$ and an observer at distance $m$ from all other points. Fill in the missing integers and add $m^2$ labels at distance one from 0 and each other. Each such label has distance $\min(m,j+1)$ to the grid point $j$ and distance $m$ to the observer. For $r=2$ all additions have center 0. For $r=3$ the point 2 has center 3. The observer's normalized loss is

$$
r-\frac{2r}{m-r+3}-\frac{m}{m+2+m^2}.
$$

For $r=2$ the script also checks just inserting 1. In that case the last denominator becomes $m+2$ and the loss tends to one.

## Expected output

```text
687 small pseudometrics at three scales, 210195 stability comparisons.
100 seeded line trials with matchings, exact duplicates and near duplicates.
k=60: fairness ratio 59/61, matching ratio 120/31.
m=24: normalized loss for a single insertion 298/325.
m=24, r=2: normalized loss for a batch 13546/7525.
m=24, r=3: normalized loss for a batch 3263/1204.
Decoded every hidden pair and the equilateral case for 4 <= n <= 12.
```
