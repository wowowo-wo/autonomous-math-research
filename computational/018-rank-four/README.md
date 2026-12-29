# 018 · Finite checks for the 274-vertex graph

Run `python computational/018-rank-four/check.py` from the repository root
with Python 3.10 or later. Only the standard library is needed.

[check.py](check.py) constructs the conflict graph $H$ of the
[paper](../../preprints/018-rank-four/paper.pdf) from the signs in 13
Peres–Mermin squares and the ten tests. Its complement is the graph $G$
for fitting rank. The script counts 274 vertices and 1,372 edges in $H$,
checks the four axes form a clique and rules out a five-clique by search.
Thus $G$ has independence number four.

For each $d$ from 1 to 8 the script computes the ten signed permutation
products. It then constructs a basis of $d$ vectors at every vertex in
dimension $4d+1$. At a test vertex it solves the orthogonality equations
from the four neighboring planes. Each equation says that two coordinates
are equal or opposite. Each consistent connected component gives one
basis vector. A sign contradiction forces every coordinate in that
component to vanish. When only $d-1$ vectors result, the script adds the
same extra coordinate at every test that needs it.

Two bit masks record each vector's support and negative entries. Exact
integer dot products check every edge and every pair of basis vectors at
the same vertex. The squared norms are 1, 2, 4 or 8, so the diagonal Gram
blocks remain invertible in every characteristic other than two.
Scaling the dual basis rows by the inverse squared norms gives identity
diagonal blocks in a fitting matrix.

These witnesses check upper bounds at the listed sizes. They do not
establish the rank lower bounds or nonattainment. The Python code is
outside the formal verification.
