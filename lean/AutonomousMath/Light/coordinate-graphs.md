# Identifying the coordinate graphs with the finite replacements

This note is a mathematical comparison of [the coordinate model](Light/TwinEdges.lean) with [the manuscript](../../../preprints/045-lipschitz-dimension/one-dimensional.tex). The general identification below is a paper argument. The Lean proof of [the local obstruction](Light/TwinMain.lean) does not assume this identification. In particular it does not appeal to a general statement about extensions of finite graph metrics.

## One replacement

At stage $j$ measure distances in units $d_j$ and keep the first $j+1$ coordinates. In these units the old vertices have integral coordinates. Each oriented edge $xy$ has vector $y-x$ with entries in $\{-1,0,1\}$ and with at least one nonzero entry. In the next stage, with $n$ steps to the middle, the old coordinate vector at height $h$ is

$$
  2n x+h(y-x),\qquad h=0,\ldots,2n.
$$

The last coordinate is transverse. The old endpoints receive last coordinate zero. A straight subdivision uses a single route with last coordinate always zero. For a tree stage let $n=2^m$. During the first half, after the unit stem, the path to a leaf makes signed runs of lengths $n/2,n/4,\ldots,1$ in the transverse coordinate. Indeed [fork](Light/TwinPattern.lean) appends to the first signed run the path in the chosen half with its stem removed. The successive signs are the choices of halves of the dyadic interval, beginning with the most significant binary digit of the leaf index.

These partial signed sums are exactly the centers of the successive dyadic subintervals of $[-n,n]$. Distinct subtrees after a split have disjoint remaining transverse ranges. More precisely, on either side of the split the initial run moves strictly to that side and the remaining lengths sum to less than the length of that run. This identifies all shared path prefixes. The final offsets are $2i+1-n$ for $0\le i<n$. Reflecting the tree in height $n$ and adding the consecutive unit steps of the middle row gives precisely the subdivided pair of trees with the horizontal path. Each step has integral coordinates of absolute increment at most one, with equality in some coordinate, by the displayed interpolation or the horizontal step.

## No extra identifications between cells

Represent each edge by the straight segment between its coordinate vectors. The starting graph is embedded. If the current graph is embedded, the projection of the next graph onto the old coordinates, divided by $2n$, maps each new cell to its parent segment. Only the two terminals of a cell project onto the endpoints of its segment. Hence distinct parent cells meet only at their common terminals.

Within a parent the projected point determines its height, since the parent edge vector is nonzero. Thus the preceding description in height and transverse position is faithful. In particular the row meets the two trees only at the leaves. This proves the embedding assertion by induction. It also shows that an old vertex in the interior of some unrelated cell cannot give a shortcut.

## Distances

Replacing an old edge gives a path of precisely its old length. In the other direction split a walk between old vertices at successive visits to old vertices. Each resulting piece lies within one replacement. Discard a return to the same terminal. A piece between distinct terminals costs at least the length of the old edge by its change in height. Replacing every such piece by its parent edge therefore never increases length. This proves isometric inclusion of each finite vertex metric in the next one.

A walk in [the union](Light/TwinWalk.lean) uses only finitely many levels. Expand all its edges to the largest of these levels and the levels of the two vertices under comparison. Each expansion preserves the cost. The previous paragraph lets us project to the earliest common vertex stage without increasing cost. Conversely every finite-stage walk is a walk in the union. Thus the infimum in [TwinMetric](Light/TwinMetric.lean) agrees with every later finite-stage distance on an old vertex set. Lean separately checks the distances for every edge, each leaf to its two terminals, and every pair of leaves on one row in [TwinRigid](Light/TwinRigid.lean).

## Finite regression check

Run `python3 ../../../computational/045-lipschitz-dimension/check_fans.py` in this directory. The [script](../../../computational/045-lipschitz-dimension/check_fans.py) computes the fan both by the recursion and directly from dyadic centers for depths one through eight. It then checks a depth-three fan, a fourfold straight subdivision and a depth-four fan replacement. It compares all old pair distances by breadth-first search in integer units, checks counts and degree, and tests distinct edge midpoints. The small subdivision is for finite checks only.

| Stage | Vertices | Edges | Ordered old pairs checked |
| --- | ---: | ---: | ---: |
| First fan | 51 | 64 | 4 |
| Subdivision | 243 | 256 | 2,601 |
| Second fan | 33,267 | 40,960 | 59,049 |

The finite checks do not establish the local covering upper bound, the behavior of all tangents, or the existence of a filling surface.
