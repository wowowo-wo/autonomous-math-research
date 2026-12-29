# Fitting a complete table of planar distances

`check.py` fits points in the Euclidean plane to a complete table of rational distances. The objective is the largest absolute error over all pairs. The program implements the construction independently of the Lean proofs in `PlaneFit`. It uses the Python 3.10+ standard library and exact arithmetic throughout.

## Run the checks

From this directory, run the following command with assertions enabled.

```sh
python3 check.py
```

Expected output

```text
7 exact examples, including a triangle with irrational height
64 three-point tables with known optimum, 34 exact
3 rejection mechanisms and the small-diameter branch
3 noisy examples with independent planar witnesses
```

## Fit a table

Pass a square JSON array on standard input. Entries are distances, with zero diagonal, symmetry and nonnegative values required. The triangle inequality can fail. Integer and decimal literals are read exactly, and strings such as `"1/3"` encode fractions.

```sh
echo '[[0,0.5,"1/2"],[0.5,0,0.5],["1/2",0.5,0]]' | python3 check.py --fit
```

The output is a JSON object whose numbers are strings. All lengths use the input units.

* Each pair `[x,y]` in `points` represents $(x,y\sqrt h)$, where $h$ is the shared integer `radicand`. Points keep the input order. In this example the third pair is `["1/4","1/4"]` and $h=3$, giving height $\sqrt{3}/4$.
* `tolerance` is zero for an exact realization. Otherwise it records the first successful trial and the output coordinates are rational, with $h=1$.
* `error_bound` bounds the largest absolute distance error of the returned points. It can exceed `tolerance`. For example, the table below has optimum $1/3$, and the returned points have error $1/2$.

```sh
echo '[[0,1,1],[1,0,3],[1,3,0]]' | python3 check.py --fit
```

Before returning, the program checks the bound $B$ against every input distance $d_{ij}$ by verifying

$$
\max(0,d_{ij}-B)^2
\le (x_i-x_j)^2+h(y_i-y_j)^2
\le (d_{ij}+B)^2.
$$

For positive tolerance $e$, the program first encloses each output distance between consecutive multiples of $e$ using integer square roots. It takes the largest possible error over these intervals, capped at $10^{28}e$, then applies the squared check above. The check also runs when Python assertions are disabled.

## Construction

Let $C$ be the least common multiple of the denominators, $A=Cd$ the integral table and $M$ its largest entry. An empty or all-zero table needs only coincident points. Otherwise, choose the first longest pair $(a,b)$ in index order and set

$$
p_i=A_{ai}^2+M^2-A_{bi}^2,\qquad
H_{ij}=(2M A_{ij})^2-(p_i-p_j)^2.
$$

The horizontal projection is $p_i/(2M)$ in the integral units. The first step, `line_test`, tests whether $H$ consists of squared distances on a line. It takes a maximum $h=H_{ak}$ of row $a$ and rejects any negative entry of that row. If $h=0$, it requires all of $H$ to vanish. For $h>0$, set $z_i=H_{ai}-H_{ik}+h$ and check $(z_i-z_j)^2=4hH_{ij}$ for all pairs. Success gives vertical coordinates $z_i/(4M\sqrt h)$ in the integral units. The program absorbs a perfect-square radicand into the coefficients.

After an exact-test failure, start with $\varepsilon=1/(10^{10}M^7)$ and double until the first successful trial. Each trial uses the following rules.

1. If $M\le 10\varepsilon$, return coincident points. Otherwise use $Q=H/(2M\varepsilon)^2$ and $r_{ij}=A_{ij}/\varepsilon+3$. Reject any $Q_{ij}<-100r_{ij}$. Residuals in $[-100r_{ij},0)$ are allowed.
2. Assign sign zero to pairs with $Q_{ij}\le 200r_{ij}$. For each two remaining pairs $(i,j),(k,\ell)$, form $T=Q_{i\ell}+Q_{jk}-Q_{ik}-Q_{j\ell}$ and $R=\max(r_{ik},r_{j\ell},r_{i\ell},r_{jk})$. Require equal signs when $T>400R$ and opposite signs when $T<-400R$. Reversing one pair negates both its sign and $T$, so one orientation per pair suffices. Start each component with sign $+1$, propagate the requirements and reject any conflict.
3. Round $\sqrt{\max(0,Q_{ij})}$ and $\sqrt{r_{ij}}$ up to integers $t_{ij}$ and $u_{ij}$ using `isqrt`. For every ordered pair impose
   $$
   Y_j-Y_i\le s_{ij}t_{ij}+10^{12}\frac{r_{ij}}{u_{ij}+t_{ij}}.
   $$
   The reverse arc supplies the lower bound. Bellman–Ford with all initial potentials zero either detects a negative cycle or returns rational heights. On success the points in the original units are $(p_i/(2MC),\varepsilon Y_i/C)$.

The gap bound in `PlaneFit` makes the starting tolerance a lower bound on every achievable error in integral units after an exact-test failure. A fit of error at most $\varepsilon$ guarantees success at that trial, for any consistent signs. Hence the search terminates by the first level reaching $M$. The preceding rejection, or the gap bound at the first level, gives $e=\varepsilon/C\le 2\,\mathrm{OPT}$. This argument needs no monotonicity of the trial outcomes. The soundness bound gives error at most $10^{28}e$. These constants can allow considerable slack in the computed placement.

Each trial uses $O(n^4)$ sign comparisons and $O(n^3)$ arc relaxations for $n$ points. The program stores $O(n^2)$ numbers and computes the sign comparisons as needed. Arithmetic costs depend on the sizes of the rational numbers.

## What the examples check

For three readings $a\ge b\ge c$, the optimum equals $\max(0,a-b-c)/3$. Indeed, changing each reading by at most $\delta$ reduces the triangle defect by at most $3\delta$, and adjusting all three toward equality attains the bound. The program compares the exact branch and the positive search against these optima for all ordered triples of readings in $\{0,1,2,3\}$.

At tolerance $10^{-16}$, the readings $(1,1,3)$ violate the lower bound on a residual, four equidistant points force a sign conflict, and a baseline of length eight with two points at distance five from each endpoint and each other gives a negative cycle. Separate tests check ties at the sign thresholds, integer square roots near perfect squares and two inconsistent prescribed midpoints.

The last three examples use an almost collinear configuration, two pairs of diameter $10^3$ separated by $10^{20}$, and a rectangle scaled by $10^{16}$ with one reading increased by one. Each comes with independently specified points. The program checks their error by squaring, then compares the selected tolerance with twice that witness bound. The rectangle also exercises nonconstant Bellman–Ford potentials. These finite checks cover the implementation on the stated inputs. The Python source itself is outside the Lean verification.
