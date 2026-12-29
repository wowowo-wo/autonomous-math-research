# Finite checks for triple reports

Run the following command at the repository root with Python 3.10 or later and assertions enabled.

```sh
python computational/022-triple-reports/check.py
```

The program uses only the standard library and exact integer or rational arithmetic. It checks finite cases of the [paper](../../preprints/022-triple-reports/paper.pdf) independently of Lean.

## Five comparisons

The first test examines every ordered pair of labeled simple graphs on five vertices. Each triple contributes two bits recording whether it contains at least two edges and whether it contains three. A comparison $A\preceq B$ holds when every bit set for $A$ is set for $B$. The program checks that the lost edges form a matching and that a connected graph stays connected.

On five vertices the large-component hypothesis requires a connected starting graph. The program counts all chains from such starts by dynamic programming. For a chain ending in $A,B$, the allowed next graphs are exactly the successors of $B$ that contain $A$. The program intersects these two sets as bit masks. It stores the number of histories ending at each ordered pair and the union of their initial edge sets.

This union detects any failure. An edge in the union but absent from the final graph witnesses a loss in at least one history. The loss counts below count terminal pairs admitting such a history. After three comparisons 1,680 pairs admit a loss. After five, every initial edge survives in all 10,245,453 chains. At even steps inclusion follows directly from the two-step nesting condition.

## Clipping and equal reports

The second test enumerates all $3^{10}$ length assignments from $\{1,2,3\}$ on five labels and all $2^{15}$ assignments from $\{1,2\}$ on six labels. It sorts the lengths on each triple and discards assignments violating a triangle inequality. A report is ambiguous when at least two retained metrics have exactly the same table. Within each group the clipped metrics must coincide, and the largest original length on each pair must be at most twice the smallest.

At decreasing thresholds the program computes each vertex's cap in two ways. One uses the original edges. The other inserts all three edges of a triple when its reported middle length reaches the threshold. The program compares the caps, checks that the clipped array is a metric with the same caps, and verifies that the shortened edges have no component of order five or more. Preserving the caps implies that clipping again changes nothing.

## Rational examples

For $n=5,6,8$ the script checks both extremal pairs at each of the eight ratios
$1,11/10,5/4,159/125,14/11,3/2,2,7/3$.
The ratios $159/125$ and $14/11$ straddle the switch between $R^5$ and $R^3+R$. Each example attains the stated factor on the distinguished pair. The script also recovers each clipped distance by taking the maximum over five-point restrictions. It tests the construction with one omitted triple and an additive example with integer lengths from 5 through 10.

For each target and each ordered choice of three ratios from this list, the program checks the multiplicative forms of the modulus and penalty inequalities and the formula for the squared weight $W(z)^2$. These are sample evaluations. The checks do not implement the estimator, establish complexity bounds or certify the general theorems.

## Expected output

```text
Five vertices: 1024 graphs, 131409 ordered comparisons
  k=1: 39585 chains, 39585 terminal pairs, 20040 pairs allowing a lost initial edge
  k=2: 298452 chains, 27105 terminal pairs, 0 pairs allowing a lost initial edge
  k=3: 1223889 chains, 22185 terminal pairs, 1680 pairs allowing a lost initial edge
  k=4: 3871596 chains, 22185 terminal pairs, 0 pairs allowing a lost initial edge
  k=5: 10245453 chains, 22185 terminal pairs, 0 pairs allowing a lost initial edge
n=5, lengths=(1, 2, 3): 23352 metrics, 17922 reports
  2177 ambiguous reports, 13775 metrics changed, 0 with unequal caps
n=6, lengths=(1, 2): 32768 metrics, 31603 reports
  521 ambiguous reports, 1695 metrics changed, 4368 with unequal caps
Sharp examples: 48 metric pairs over 8 rational ratios
Omitting one triple: 24 metric pairs
Additive example: report error 1, clipped distance error 5
Scalar checks: 1024 target and radius combinations
```
