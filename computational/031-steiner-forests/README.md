# Exact checks for nested minimum spanning trees

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script uses only the standard library. All costs, cutoffs and ratios are computed with integers or exact rational numbers. It requires no input files.

## The estimator on small metrics

For one through four named vertices, the script exhausts all metrics whose nonzero distances lie in $\{1,2,3\}$. On each metric it tests every undirected demand set and every independent label vector in $\{0,1,3\}^n$. It enumerates all edge purchases to find the minimum cost of each partition into connected components. It also computes those costs independently by summing minimum spanning tree weights on the blocks. Minimizing across partitions respecting every demand gives the Steiner forest optimum $\mathrm{OPT}$. Vertices without demands remain available as Steiner points. Adding one maximum label per block before minimizing across all partitions gives $P$.

Write $D$ for the maximum label and choose the least integer $p\ge 2$ with $p^p$ at least the number of positive labels. A zero maximum gives estimate zero. Otherwise, at each $b_i=D/p^i$ for $0\le i<p$, select the points with labels at least $b_i/p$. On these points the script compares three calculations.

1. Cap the weights of an uncapped minimum spanning tree at $b_i$ and add $b_i$.
2. Cap every distance at $b_i$, recompute a minimum spanning tree, and add $b_i$.
3. Minimize the cost of an uncapped forest plus $b_i$ per component by enumerating partitions of the selected points.

The sum of the resulting scores plus $D$ is $Z$. The checks are

$$
 P \le Z \le (1+2p)P,
 \qquad
 \mathrm{OPT}\le P\le 2\,\mathrm{OPT},
 \qquad
 Z\le \left(1+2p+\frac{p}{p-1}\right)\mathrm{OPT}.
$$

The two comparisons to $\mathrm{OPT}$ use labels given by maximum incident demand lengths. The script also tests a six-point star with a center outside every selected set, a line with labels at band boundaries, repeated demands, an unused point and a loop, and 24 reproducible shortest-path metrics on five to seven vertices. These larger examples use partition enumeration. The computations use exact MST weights throughout, without simulating a randomized weight oracle.

## The two networks

The script builds every round for $h=4$ and the first two rounds for $h=5$. For $B=h^2$ it multiplies all lengths by $B$ to keep the incoming links of length $D/B$ integral. Every snapshot is checked as follows.

- Compress each new chain, discard dangling tails, and take the smaller cost of parallel routes. This must recover the previous weighted graph exactly in each network.
- Check that the tree spans and the endpoints of every extra edge are connected by strictly cheaper tree edges. This certifies uniqueness of the same named MST. For snapshots with up to 648 points, a separate all-pairs Dijkstra computation checks the two metric closures directly. Every nontree distance must exceed the largest weight on the tree path. It also compares every old pair distance with the previous snapshot.
- Check that the demands are a perfect matching, with every label threshold selecting the vertices of the corresponding snapshot. A common scalar coordinate rises by the length of each edge. It gives a lower bound on every demand distance in both networks, attained on the corresponding tree path.
- Take the union of the unique paths serving the matching in the tree. Its cost is the tree optimum. In the augmented network, verify the proposed purchases and check that they connect each demand. Their cost is an upper bound on the augmented optimum. Both totals must agree with the respective charge formulas.
- Evaluate $Z$ from the histograms of the observed tree weights. Check it against the exact tree optimum from below and the stated multiple of the augmented solution cost from above.

A separate padding check attaches matched pairs of three distinct small lengths, then an unused leaf. It recomputes the two full distance tables and checks named MST equality and uniqueness on every nonempty positive level set. For $4\le h\le128$ the script also checks the vertex and charge bounds by integer arithmetic alone. Those arithmetic checks do not construct the larger graphs.

The output of a successful run is

```text
Checked 510 integer metrics, 31047 demand sets and 39720 arbitrary label profiles.
Checked a star, a line and 24 seeded shortest-path metrics.
Checked h=4 through round 4 on 166024 vertices. Tree optimum / sharing cost = 769681/371686.
Checked h=5 through round 2 on 1510 vertices. Tree optimum / sharing cost = 877/464.
Checked the size and charge formulas for 4 <= h <= 128.
```
