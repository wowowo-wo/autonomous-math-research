# Finite checks for adaptive reconstruction

Run `python3 check.py` with Python 3.10 or later. The check uses only the standard library and takes a few seconds.

The program builds the hidden graph first. All edge lengths are doubled, so shortest paths use integer arithmetic. Its inputs include all 256 choices on a two-by-two grid with two binary blocks, 25 choices with two five-symbol blocks and 64 with three four-symbol blocks. The last two grids have one cell. On a three-by-three grid with two seven-symbol blocks it changes each of the 18 coordinates of a constant word to each of the six other symbols. The 453 tests include zero, two, three or five extra leaves in addition to the extra hub.

For each input the script checks the edge budget, diameter and six allowed distances. It checks every pair involving a cell and an indexed block label against the corresponding equality test, then compares every other distance with the value on the constant input.

For the certificate it computes shortest path upper bounds using only the selected measurements. To certify an unmeasured distance between x and y it checks that a measured pair a,b satisfies

$$
d(a,b) = U(x,a) + U(x,y) + U(y,b),
$$

where U is this upper bound table. By the triangle inequality every completion has distance at least U(x,y), so the measured data determine the whole table. The small examples check the construction independently of the symbolic bounds on family size and query complexity.
