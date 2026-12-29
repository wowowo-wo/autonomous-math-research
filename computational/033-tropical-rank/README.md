# Exact checks for tropical rank and metric products

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script uses only the standard library and reads no input. It compares assignment sums as integers, clearing denominators in the rational examples. Equal maximizing permutations count separately. Through order five the script enumerates permutations. On larger blocks it keeps the two best partial scores for each set of assigned columns.

## A rank-eight matrix of order 32

Use the labels $0,\ldots,31$. Set $A_{ij}=-1$ when $j-i$ is a nonzero square modulo 43, and zero otherwise. The script verifies the tournament identities, so $A+A^{\mathsf T}$ has a strictly winning diagonal and rank 32.

For the lower bound on $\operatorname{trk} A$, the rows $(0,1,2,19,7,3,4,5)$ and columns $(30,31,24,15,25,11,16,17)$ give top scores $0,-1$. Both the subset recurrence and enumeration of all $8!$ assignments check this certificate. For the upper bound, the script checks every five-row set. At most three columns have a minus one in all five rows. As shown in the tournament proof in Section 3, a unique optimum allows an ordering with every entry above the diagonal equal to minus one. At order nine or more the first five rows and the last four columns would contradict this count. Thus the rank is exactly eight.

This example gives a concrete instance of the construction in Section 5. The script checks the metric on 64 labels and the 32 prescribed pairs in its square at three scales $k$. Every permutation other than reversal must miss at least two prescribed targets, losing at least $k$ for each. One exchange attains loss $2k$.

## Other checks

- Enumerate all labeled tournaments on two through five vertices and compute tropical ranks by independent row and column selection. Check the cyclic three-point tie despite positive exchange losses. Check the corner count for $1\le m\le256$ with integer square roots.
- For all 24 three-label metrics with nonzero distances in $\{1,2,3\}$, compare the list error at lengths two and three with the paired error in the sum product with three line levels $0,1,10\operatorname{diam}X$. For each subset of $2k$ distinct points, compare the best pairing, counted in both directions, with the second-best unrestricted permutation. The positive part of the difference is the largest necessary allowance on that subset. Repeated labels force a competitor by exchanging two images. The script also checks the list bound for maximum products with a two-point space of diameter two.
- In the last separation example, take four pairs on level one and two on level two. Check the three-pair test on every six-point subset, a strict two-pair witness and a winning four-by-four assignment.
- In the positive endpoint example, check every exchange test of length four on the first four pairs, up to simultaneous reordering. In the open endpoint example take $C=0,5/2$. For each $2\le k\le8$, the gap on the prescribed lists is $C+1/(k-1)+1/k$. The two gaps add when the lists are paired coordinatewise in the sum product. These are checks of finite configurations. The conclusions about infimal errors on infinite spaces use the proofs in the paper.

## Expected output

```text
Ranks of 1098 tournaments of orders 2 to 5: {2: 4, 3: 230, 4: 744, 5: 120}.
Checked the corner count for 1 <= m <= 256.
Checked the line and maximum products for 24 three-label metrics.
Explicit 32 by 32 example: rank 8, rank after adding the transpose 32.
Square witnesses on 32 pairs have exact losses 2, 14 and 2000.
Two-level example: zero paired error at three pairs, list gap 2 at order four.
Checked the endpoint examples and additive gaps on finite initial segments.
```
