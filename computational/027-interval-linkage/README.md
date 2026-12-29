# Single linkage on all intervals

Run `python3 check.py` with Python 3.10 or later. The script uses only the
standard library, with integer distances and rational grid thresholds.

```text
OK metrics=486 comparisons=83349 forced_moves=38 bypass=39402
```

## Two graph constructions

For stretches 3/2 and 2, `small_graph` rounds each distance up on a
geometric grid starting at the minimum distance. It retains a pair if
deleting its edge disconnects the endpoints on their own span at that
threshold. A flood fill tests for an alternative path.

For stretch 5/2, `large_graph` recursively splits the order in half.
On each side it scans outward from the cut and keeps nearest predecessor
edges. At each scale it contracts the resulting roots in prefix order.
It adds bridges from separated representatives on the left to the first
eligible label on the right. The grid ratio is 17/16.

The script also checks the count for each cut. At scale `t`, the two
sets of active roots and the set of representatives contributing bridges
are each separated by more than `t/16`. Each charged label has a witness
at distance in `(t/16, 8t]`. The script computes maximum packing sizes
at radii `t/48` and `20t` by exhaustive search with memoization. It checks
each of the three counts against twice the difference of packing sizes
and sums these differences across scales. This search is a verification
step for small examples.

## Direct comparisons

The examples include all 482 metrics on four ordered labels with
off-diagonal entries in `{1, 2, 3}`. Three examples on twelve labels use
a reordered line, a binary ultrametric and a metric whose distances
strictly decrease with the order gap. In the last example, every pair
is indispensable at stretch one. The final example uses 25 ordered words.

For every interval of at least two labels, the script computes single
linkage by minimax Floyd–Warshall on the complete graph and each of the
three retained graphs after restriction. It checks connectivity and
both stretch inequalities on every pair. For each small stretch it also
verifies that no merger is delayed beyond its first grid level.
The 83,349 comparisons count each interval, pair and construction
separately.

## A forced edge just above the cutoff

The word example uses two stages, eight bits and zero-based indices.
A state chooses keys `i` in `{0, 4, 5, 6, 7}` and `j` in
`{3, 4, 5, 6, 7}` starting from `(0, 3)`. A key increment of `s+1`
adds `513^s` to the corresponding offset and sets bit `s`. The choice
`(4, 7)` would set the same bit twice, leaving 24 states. A further word
with a changed bit and unchanged letters exercises the distance cap.

The integer displacement metric takes the largest stage bill, capped at
`256 * 3^9`. The price for type `s` at stage `l` is
`4^l * (3^9 + 3^(8-s))`. A bill below the cap forces every coefficient
into `[-256, 256]`. Balanced base 513 digits therefore recover the only
possible coefficients from the offset differences. The script checks the
side, key and bit equations and all metric axioms.

For each of 38 unit moves, the script checks that only this edge can
change the relevant tail sum on its span at twice its length. It also
deletes the edge and tests connectivity directly. Both small-stretch
graphs retain all 38 moves. The graph at stretch 5/2 omits nine.

In particular, edge `(0, 20)` has length 19,692. After deleting it, the
endpoints stay disconnected on their span through threshold 39,401 and
connect at 39,402. This is only 18 above twice the original distance.
The graph at stretch 5/2 realizes that same merger time without the edge.
