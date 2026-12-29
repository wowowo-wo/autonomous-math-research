# Exact checks for finite similarity fitting

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script takes a few seconds and uses only the standard library. All arithmetic is over integers or `fractions.Fraction`. The square-root comparisons use squaring and integer square roots.

## Finite instances

The script exhausts the 64 symmetric binary tables on three labels, including arbitrary diagonals. It tests each table with masses proportional to `(1, 1, 1)`, `(1, 2, 3)` and `(4, 0, 1)`. Additional cases include 24 reproducible rational examples with four to six labels, repeated and perturbed rows, a zero range bound, and the similarities obtained from 13 finite metrics. Each metric is tested with every possible root.

For the equal-height lemma alone, the script also fits all 729 symmetric four-label tables with diagonal two and other entries in `{0, 1, 2}`. Each table is tested with counting measure and weights `(2, 3, 5, 9)`. At every merge it checks the exact change in ordered triple defect, the upper bound on the cost of copying the deleted row, and the ultrametric inequalities after expansion. A three-label example attains the counting-measure bound.

## Partition and fitting checks

For a small prescribed value of $k$, the script enumerates the law of $k+1$ independent occurrences, grouping equal multisets with their multinomial weights. It checks the charge at every column when a pair is removed, then checks the mean charge and radius estimates. Repeated occurrences remain distinct during the pairing. These full averages cover $k=1,2$ on the binary tables and $k=2,3$ on the rational examples.

For positive mean defect $H$ it also runs the fitting procedure at $k=\lfloor\sqrt{b/H}\rfloor$, where $b$ bounds the entries. Larger values of $k$ use the direct radius checks without enumerating the occurrence law. For $H=0$ it checks exact agreement on the positive-mass support.

Each partition uses minimum-radius centers and nearest-center assignment. The script checks the closed and open ball masses, cell separation, mean row cost and conditional distributions. It enumerates every positive-probability pair of representative maps. For each pair it checks the effect of clipping and the loss after lifting the result back to the original labels. Summing the outcome probabilities gives a separate check of the diagonal and off-diagonal sampling laws. It then checks the joint expectation against

$$
4V+6kH \le \frac{96b}{k+1}+102kH,
$$

where $V$ is the mean row distance of two independent representatives from one cell. Successive choices by conditional expectation yield a fit whose loss is at most $198\sqrt{bH}$ at the selected scale. The enumeration is an independent small-instance calculation and makes no runtime claim for the general construction.

The script rebuilds the cluster hierarchy and checks that its common-ancestor heights give back each fitted entry. The metric checks include both gap identities, strict positivity in the ultrametric fit, the four-point condition in the tree fit, and preservation of distances to the root.

## Sharpness checks

The three families use $m=1,2,3,4,8$.

- For the zero-diagonal matching, the loss of the zero fit is $1/(2m)$ and the mean defect is its square. For $m\le3$ the script also exhausts all symmetric binary ultrametric similarities, allowing zero diagonal entries.
- For the staircase, the mean defect vanishes. The script enumerates choices of $m$ levels on the $2m$-point grid and checks the total absolute error on a high row. Grid levels suffice because a median minimizes the absolute error of all values assigned to one level. The example with levels rounded upward checks the corresponding order $1/m$ upper bound.
- For disjoint four-cycles, direct sums over ordered triples and quartets verify both mean gaps, including repeated labels. The four-point sums on one cycle are 4, 2 and 2. Making the largest two tie costs at least two units of absolute error on unordered pairs in that cycle. The twin-pair ultrametric attains the resulting ordered mean error $1/(4m)$.

A successful run prints

```text
Checked 1458 equal-height fits and 278 weighted inputs (107 with zero defect).
Checked 539 partitions, 435 complete pairing averages and 3687 joint outcomes.
Checked 13 metric inputs and all three sharpness families.
```
