# 019 · Finite checks for colored and uncolored dimension growth

Run `python computational/019-dimension-growth/check.py` from the repository
root with Python 3.10 or later. The script uses only the standard library.

## Two metrics on words

The [paper](../../preprints/019-dimension-growth/paper.pdf) uses shortest
paths in the undirected shift graph. The [Lean proof](../../lean/AutonomousMath/DimensionGrowth/DimensionGrowth/Metric.lean)
uses word length minus the length of a longest common contiguous substring
within each block of words of the same length. [check.py](check.py) computes
the two distances separately on all binary words of lengths 1 through 6
and ternary words of lengths 1 through 4.

* The triangle test for the substring metric covers 851,472 ordered triples.
  In 6,350 ordered pairs the substring distance is strictly smaller than the
  shift distance.
* For every integer $h\ge0$ with $2h<n$, the script partitions the words
  by their middle $n-2h$ letters. It checks the diameter bounds $4h$ and
  $2h$ respectively, and checks that each closed $h$-ball meets at most
  $2h+1$ parts.
* On the nine words of length two over three letters, the script tries
  all 512 assignments of two colors. For the substring metric, exactly
  two assignments have all monochromatic 1-components of diameter at most
  one. They separate constant words from the rest, up to exchanging colors.
  For the shift distance no assignment works.

## Covers and local color reduction

At scale one, the script enlarges each label class by $h=\lceil N/2\rceil$
and tests the resulting cover's pointwise multiplicity. It tries all
connected labeled graphs on four vertices, all assignments of four
ordered labels and all $N$ from 1 to 4. It adds six cycles with more
than $N$ distinct labels. In the 22,334 cases passing the multiplicity
test, the script performs $\lfloor N/2\rfloor$ synchronous updates. It
checks the number of colors and the label and diameter constraints on
every monochromatic component.

For a separate one-round test, the script constructs 495 inputs on an
oriented 12-cycle by repeating a block of four increasing labels. Two
local views are incompatible if they occur at adjacent vertices of one
of these inputs. The tested pairs already form a nonbipartite graph,
ruling out a deterministic one-round rule with two output colors.

## Degree three

The script applies the path replacement of Section 5 to the complete
graph on five vertices and to the shift graph of three-vertex walks
on a triangle. With $P=6$ and $L=24,48$ the resulting graphs have
265, 505, 567 and 1,071 vertices. It checks maximum degree, both distance
inequalities for every pair, the bound for representatives of adjacent
vertices and the four-color construction at integer scales $0<t<L/8$.

These are finite tests of parts of the constructions. They do not
establish the asymptotic separation, the infinite-cardinal results
or the general round lower bound. The Python code is outside the formal
verification.
