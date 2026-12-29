# Finite checks for the weighted barrier argument

Run `python3 check.py` with Python 3.10 or later. The script uses only the
standard library, integer arithmetic and deterministic enumeration.

The script enumerates simple paths, including trivial paths, to check the
input labels and compute canonical labels for the output order. A separate
flood fill computes components. It checks each blocked entry against the
paths that avoid the opposite label. The cheapest balanced barrier depends
only on the current graph, rows, prices and weights. The script fixes that
choice before comparing it with the residual sets.

For each residual it checks the two loss identities and containment of the
barrier in the cut for pairs with disjoint cells. It checks the weighted fee
and conflict estimates under their respective hypotheses. For every light
stable residual it finds a positive-weight pair witnessing the balanced cut
and checks the chosen barrier's charge against 64 times the loss.

## Cases

* All 75 labeled graphs on one through four vertices are included. Through
  three vertices the script tries every label family with unit weights and
  with the corresponding prefix of `(0, 1, 23)`. It retains all 1,226 cases
  satisfying coverage on positive-weight rows. Four vertices add 773 distinct
  graph and label combinations from all 24 orders per graph.
* On these small graphs the script visits every induced subproblem. In each
  connected subproblem of positive weight it tests every residual. It
  maximizes retained mass over stable subsets at all 317 scales to check the
  budget inequalities for deletions and splits. Integer component weights
  allow exact flooring of the thresholds.
* Fourteen additional cases use stars on 25, 65 and 66 vertices and a
  73-vertex tree with 24 arms. Selected residuals exercise zero loss, unit
  loss, light components of weight exactly one twenty-fourth of the total
  and both sides of the fee and stability tests. A 99-percent component
  permits a barrier of price 1. Raising its weight from 99 to 100 while
  leaving the other weight at 1 increases the minimum price to 18.
  Zero-price centers exercise the nonnegative-price cut lemma. The large
  cases check stability component by component since losses and charges
  add across components.

The script checks that the actual weighted cost of each output order is
bounded by its deletion charges and that those charges are at most 20,289
times the initial retained mass. The finite checks complement the Lean proofs.

## Expected output

```text
OK tiny_graphs=75 cases=2013 pairs=103479 residuals=59840 light_stable=26231 paid=728 balanced=12828
```

Pairs are ordered and include repetitions. The final two counts distinguish
profitable single-row deletions from balanced barrier choices.
