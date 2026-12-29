# Exact checks for Stability of Metric Completions from Interval Data

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script uses only the standard library and takes no input. All arithmetic is integral or rational. Tables list unordered pairs in lexicographic order. The computations check the finite cases described below. The statements about arbitrary sets and limiting behavior rely on the proofs in the paper.

## Envelopes, correction and centers

On three labels the script considers all 216 interval boxes with endpoints in $\{1,2,3\}$. It enumerates all 24 metrics with entries in that set by testing the triangle inequalities directly. For each box it compares the coordinate minima and maxima of its integer members with the envelope formulas. It also checks the infeasibility verdict on boxes with no integer member.

For each feasible box and each input metric on this grid, the script finds all nearest integer members and takes their coordinate maxima. It compares the result with the one-shortcut formula and with a third calculation by Floyd–Warshall on the original upper readings capped by the allowed errors. It checks the Lipschitz factors two for the greatest nearest choice and one for a fixed allowance of one. Additional tests use all eight assignments of vertex allowances in $\{0,1\}$, including pairs with no allowance. It then compares all ordered pairs of boxes by direct maximization of nearest distances on the grid and by the endpoint formula for directed excess.

The minimax checks compute the radius by a recurrence over walk lengths and, for at most seven labels, independently by enumerating simple paths. They construct the greatest free center $D$ and compare $\min(U,D)$ with the path metric computed after clipping the edge caps. For each three-label box the script clears the denominator of the radius and enumerates all integral centers at that scale within the coordinate bounds. It checks both greatest centers and compares their errors on every pair for every integer member of the box.

For two through fourteen labels the uniform intervals $[1,2]$ give radius $1/2$. The line intervals $[|i-j|-1,|i-j|]$ give radius $(n-1)/n$. To test the line example with strict metrics, the script also shortens each successive gap in turn to $1/100$.

## Which budgets work?

For each of the 729 positive weight vectors on four labels with entries in $\{1,2,3\}$, the script first tests whether $w_{ij}=c_i+c_j$ for nonnegative vertex allowances. Enumerating $2c_i$ in $\{0,\ldots,6\}$ suffices because $2c_i=w_{ij}+w_{ik}-w_{jk}$ for distinct labels. For every vector outside this class it constructs two boxes with prescribed lengths on one or two disjoint pairs. Their exact endpoints pass the weighted comparison, but the old line metric cannot be transferred. For vectors in the class, all ordered triples and quadruples are tested with the same constructions.

For the graph criterion, each of the six pairs on four labels is missing, flexible or exact. The script examines every such pattern with two vectors of endpoint changes, $(1,1,1,1,1,1)$ and $(0,1,2,1,3,2)$. It compares two enumerations.

1. List simple cycles up to rotation and reversal, reject cycles with an exact chord and test every legal tagging. Include the individual observed-edge bounds.
2. List simple paths in the complete graph with no exact edge between nonconsecutive vertices. Charge each observed path edge its change. Subtract the budgets of missing path edges and compare the result with the budget of the closing pair. For a fixed closing transfer edge this is the strongest tagging, since an observed path edge contributes a nonnegative change when tagged as observed and a nonpositive term when tagged for transfer.

The tests compare the two verdicts on every budget vector in $\{0,2\}^6$ and $\{1,3\}^6$. They also recover the least uniform budget $K$ from the ratios of total observed change to number of transfer edges, together with the individual bounds. This value must agree with the maximum change along a simple observed path without an exact chord.

A separate calculation constructs two feasible data sets along each admissible path by shortening its observed edges. It intersects the new intervals with error intervals around the original line metric and tests feasibility by shortest paths. For each pattern and change vector it compares the verdict across all these instances with the cycle test at $K$, at $\max(0,K-1)$ and at two further budget vectors. Where the observations are connected, it also checks the change of the greatest completion on maximizing paths. A finite cap on missing pairs exceeds every transfer cap and every simple observed path length in these instances.

## Obstructions and correspondences

The relative-error example uses gaps $s,1,s$ with $s=2^{-k}$ for $k=3,4,8,16,32,64$. The endpoint ratio is at most $3/2$. The script checks infeasibility at that factor and feasibility at the larger factor forced by the path inequality. The separation example uses finite trees with up to twelve pairs of leaves. With allowances $2^{-i}$ on the two leaves at depth index $i$, it checks that the greatest corrected distance between the two central points is $\min(1,2(2+K)2^{-m})$ for $m$ leaf pairs and weighted error $K=1,5$.

Finally, the script lists all correspondences for one pair of three-label boxes and one pair with three and two labels. It pulls back the integer members along each correspondence and compares the direct maximum of the two directed excesses with the endpoint cost. For the three-label example in the paper it checks the minimum common-correspondence distance $1/4$ and compares the unordered triples of distances on a tenths grid.

## Expected output

```text
Checked 24 metrics, 213 feasible boxes and 45369 directed excesses on three labels.
Checked both sharp width bounds for 2 through 14 labels.
Checked 729 weight arrays, including 688 explicit failures of transfer.
Checked 729 observation patterns, 186624 budget tests and 25596 pairs of line instances.
1306 failures needed at least two transfer edges on a cycle.
Relative changes of at most 3/2 in endpoints required a factor 46116860184273879049/6.
Checked the separation example with 1 through 12 pairs of leaves.
Checked 290 correspondences and a common-correspondence distance of 1/4.
```
