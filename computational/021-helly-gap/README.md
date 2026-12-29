# Finite checks for the Helly gap

Run `python3 computational/021-helly-gap/check.py` at the repository root with Python 3.10 or later and assertions enabled. The program uses only the standard library. It tests finite instances of the [paper](../../preprints/021-helly-gap/paper.pdf) independently of Lean.

## Exact gaps on small graphs

For all 772 connected labeled simple graphs on one to five vertices and for the eight-cycle, the program computes the least enlargement for arbitrary families, equal radii, one exceptional radius and triples. It enumerates families using one positive radius below the eccentricity at each selected center. This suffices because a radius-zero ball pins a common vertex, a ball covering the graph imposes no constraint, and only the smallest radius at each center matters.

The program intersects actual balls and independently recovers the equal-radius and one-exception gaps from eccentricities and the location of approximate centers. It checks the factor-five bound and the triple bound. For graph powers of orders 2, 3 and 4 it recomputes distances by breadth-first search and checks that each gap lies between the floor and ceiling of the original gap divided by the exponent.

## Triangular grids

The program constructs ten graphs by deleting grid edges at marked levels. It compares breadth-first distances with both coordinate formulas for all pairs when the top level is at most 31, and from the centers of the two witness triples to every vertex otherwise. It computes both triples' exact errors by searching all vertices.

On the 136-vertex graph $G_{1,2}$ one unit suffices for equal radii and even for one larger radius. A triple with one smaller radius needs two. To verify the upper bound, the program enumerates 1,420 maximal cliques across the graphs joining pairs at distance at most $2r$, for common radii $1$ through $15$. With an extra ball of radius $t>r$ centered at $v$, it retains every clique member within distance $r+t$ of $v$. Every compatible set of ordinary centers lies in such a restriction. At radius 15 the full vertex set is a clique, so larger common radii require no further checks.

## Exponential budget

The program evaluates the budget using integers. For $k=2$ it constructs all 85,995 vertices and runs breadth-first search from the five witness centers. It checks both distance bounds, pairwise intersection and the exact error one.

For $k=2,4,6,8$ the witness families have 5, 17, 65 and 257 balls and require errors 1, 2, 3 and 4 respectively. The program checks walks for each type of pair up to coordinate permutation. An upper center attains the claimed error. For each smaller error, even the point of the ambient intersection with greatest time and least spatial coordinates exceeds the budget.

A further 87 tests use centers supported on disjoint coordinate blocks. In 21 cases the original ambient intersection misses the budget region. The tests check feasibility after the prescribed adjustment for equal radii, one smaller radius and varying radii. Only selected adjusted solutions undergo full walk checks. These examples do not establish the asymptotic estimates.
