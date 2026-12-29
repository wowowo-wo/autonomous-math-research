# 017 · Finite checks for multicoloring

Run `python computational/017-multicoloring/check.py` from the repository
root using Python 3.10 or later. Only the standard library is needed.

[check.py](check.py) builds the graphs in Sections 2–4 of the
[paper](../../preprints/017-multicoloring/paper.pdf) before the step that
makes them regular. It uses six vertices per variable, two comparisons to
copy a value and a single comparison for the threshold inequality.

The examples use single generators 1, 2, 4, 5, 8 and 16, the lists
(2, 3), (4, 6) and (3, 5, 7), and the four thresholds 2, 4, 8 and 16.

* **663 colorings.** For each example, each $r$ from 3 to 5 and each $d$
  from 1 to 17, the script constructs an exact or rounded coloring. It
  checks the size of every color set, the palette bound and disjointness
  on every edge. These certificates give upper bounds.
* **78 palette searches.** For $d=1,2$ the script also tests whether
  $rd$ colors suffice by backtracking over all possible $d$-sets.
  A permutation of colors fixes the initial clique. The search uses
  only the graph edges and compares its answer with monoid membership.
* **26 matrix searches.** For $r=3$ and $d=1$ the script tests feasibility
  in dimension three over each of the fields of order 2 and 3. It lists
  all rank-one idempotents $uv^T$ with $v^T u=1$ up to rescaling the
  factors. On each edge both matrix products must vanish. The three
  clique images give a basis in which the clique idempotents are the
  coordinate projections.

These checks cover finite examples. The Python code is outside the
formal verification.
