# Optimal Metric Estimates with Isometric Matchings

[Manuscript](../../../preprints/041-isometric-matchings/paper.pdf) · [Checks](../../../computational/041-isometric-matchings/) · [Build log](lean-check.log)

## When must the estimate respect the observations?

For a fixed labeled observation, an arbitrary estimated metric has optimal worst error $A/2$. The optimum increases to $\max\{A/2,M\}$ when the estimated metric has to realize the same data. The quantities $A$ and $M$ refer to the whole family of admissible metrics and the largest movement of a label under an isometry of a patch. The formula below constructs an optimum from **any** given realization and keeps every matching it admits. The worst case still ranges over the entire family.

The results concern labeled distances. There is a separate theorem explaining when observations on selected pairs suffice for this model.

[Preprint 032, Section 5](https://github.com/wowowo-wo/autonomous-math-research/blob/e208e496cbdf3aead60b4154a9aecc8aab05f917/preprints/032-metric-completions/paper.pdf) already treats optimal unrestricted centers of general metric families. Membership in one interval completion set there does not guarantee that an estimate satisfies one of several possible sets of matching constraints here.

For each point $i$ of a metric space $B$ take a labeled copy of a metric space $Q$. The within-copy distances are known. Between copies at $i$ and $j$ the data allow the points to be paired by an isometry of $Q$ at a cost of at most $r(i,j)$ per pair. A reconstruction gives a distance on **all** the labeled points.

## The data in Lean

* [`OrbitRadius.Mat`](OrbitRadius/Base.lean) records a metric with real distances and strict positivity on distinct points. [`OrbitRadius.Internal`](OrbitRadius/Base.lean) requires agreement with the given distances inside every copy.
* [`OrbitRadius.Realizes`](OrbitRadius/Data.lean) also requires the matching bound for each pair of copies. The matching can depend on the pair. This is stronger than a Hausdorff bound alone for arbitrary observations. The treatment of a Hausdorff observation requires a justification that a suitable matching exists.
* [`OrbitRadius.Bounds`](OrbitRadius/Data.lean) bundles extremal values with proofs that they are attained. It includes the functions
$$
 p(x,y)=\min_g d(gx,y),\qquad q(x,y)=\max_g d(gx,y),
$$
where $g$ ranges over the isometries of $Q$. The quantities $T$ and $M$ are the diameter of $B$ and the maximum displacement of an isometry of $Q$, respectively. The diameter of $B$ is attained at a pair of distinct points. The final extremum is
$$
 A=\max_{x,y}\bigl(q(x,y)+T-\max\{0,p(x,y)-T\}\bigr).
$$

[`OrbitRadius.finiteBounds_exists`](OrbitRadius/FiniteBounds.lean) supplies these data when $B$ and $Q$ are finite, $B$ has at least two points and $Q$ is nonempty. The proof ranges over all isometries, including the identity. It does not assume transitivity.

## Sharpness of the entry bounds

Consider the distance between $(i,x)$ and $(j,y)$ when $i\ne j$. Write
$$
 L=\max\{0,p(x,y)-r(i,j)\},\qquad U=q(x,y)+r(i,j).
$$

The two sharpness constructions address one pair at a time. [`OrbitRadius.Bounds.ceiling`](OrbitRadius/Envelope.lean) realizes $U$ by a relabeling of a sum metric. [`OrbitRadius.Bounds.floor`](OrbitRadius/Envelope.lean) gives a feasible distance at most $s$ for every $s>0$ with $s\ge L$. This handles an infimum of zero without identifying two distinct points. [`OrbitRadius.shortcut_floor`](OrbitRadius/Shortcut.lean) adds one shortcut and verifies that all within-copy distances survive. The isometries change the construction of the witness. The error criterion keeps all labels fixed.

[`OrbitRadius.Bounds.env`](OrbitRadius/Width.lean) proves the two inequalities for every realization. [`OrbitRadius.Error`](OrbitRadius/Lower.lean) requires the proposed metric to be within $R$ of every admissible metric on every labeled pair. The upper and lower witnesses together force $A\le 2R$ by [`OrbitRadius.Bounds.half`](OrbitRadius/Lower.lean), even for an arbitrary output metric. For a feasible output [`OrbitRadius.Bounds.movement`](OrbitRadius/Lower.lean) gives the additional bound $M\le R$. The pair matched by the output at small cost can have distance at least $M$ more in another realization.

## Unrestricted estimates

[`OrbitRadius.Bounds.free`](OrbitRadius/Free.lean) provides an estimate for every $R$ with $A\le 2R$. One can preserve the distances in each copy. For two points with labels $x,y$ in **different** copies, use
$$
 R+\max\{0,p(x,y)-T\}.
$$
Only the base diameter occurs here. This is a single metric, so the optimal error over all metrics is $A/2$ as well as the optimal error when only the internal distances must be preserved. The formula does not promise to respect the matching bound of every pair of copies.

## Estimates that satisfy the observations

Take any realization $f$ and put $R=\max\{A/2,M\}$. For $a=(i,x)$, $b=(j,y)$ abbreviate $p=p(x,y)$ and $t=r(i,j)$. The estimate has distance
$$
 \min\Big\{\max\{f(a,b),p+t\},\quad
 R+\max\{0,p-t\},\quad
 \max\{2R,p+2(R-T)\}\Big\}.
$$
The formula gives a value for every entry without a shortest path computation. The triangle inequality needs cases where different terms give the two distances on the right. See [the bounds for the last two terms](OrbitRadius/Cap.lean), [the mixed comparison](OrbitRadius/Core.lean) and [`OrbitRadius.Bounds.center`](OrbitRadius/Center.lean).

* [`OrbitRadius.Bounds.preserve`](OrbitRadius/Center.lean) retains the bound $t$ for every pair that has distance at most $t$ under $f$ and has $p=0$. In particular every isometric matching admitted by $f$ remains available. This makes it possible to prescribe the matching choices of any given realization.
* [`OrbitRadius.Bounds.feasible`](OrbitRadius/Center.lean) proves that the new metric is again a realization.
* [`OrbitRadius.Bounds.center_error`](OrbitRadius/Center.lean) compares it to **all** realizations, including realizations using different matchings. It proves the error bound even if the input to the formula is an arbitrary metric. Feasibility of the input is used for the separate feasibility conclusion.

## From Hausdorff data to matchings

[`OrbitRadius.Observed`](OrbitRadius/Hausdorff.lean) requires the internal data and both directed point-to-copy bounds on every observed pair. [`OrbitRadius.observed_iff_realizes`](OrbitRadius/Hausdorff.lean) identifies these observations with the isometric matching model under the following hypotheses.

1. Between any two base points there is a finite chain of observed edges of total length equal to their distance. The Lean predicate `Chain` uses concatenation with equality of lengths.
2. On each observed edge of length $t$, distinct points of $Q$ are more than $2t$ apart.
3. Every permutation of $Q$ changing every distance by at most $2t$ is an isometry, for each such $t$.

[`OrbitRadius.near_matching`](OrbitRadius/Hausdorff.lean) recovers the unique matching on an observed edge. Compositions along chains need not agree for every path. This argument gives existence at the required cost between each pair of copies. No synchronization around every cycle is assumed.

## Error thresholds and the nearest point

[The combined theorem](OrbitRadius/RadiusMain.lean), [`OrbitRadius.Bounds.radius`](OrbitRadius/RadiusMain.lean), compares each of the first two thresholds with an arbitrary real error budget $R$. [`OrbitRadius.Keeps`](OrbitRadius/RadiusMain.lean) preserves each admissible matched entry, even when other entries of that isometry exceed the matching bound. Apply it to all entries of any prescribed matching to keep the whole matching.

A third option imposes the lower bound $r(i,j)$ on **every** cross distance of the estimate. The matching distances must then equal $r(i,j)$. The possible truths still range over the original family, without the new lower bound. [`OrbitRadius.Bounds.exact_radius`](OrbitRadius/Exact.lean) proves that the optimal error for this option is
$$
 \max\{A/2,M,T\}.
$$
The extra term comes from realizations in which a pair of equally labeled points at opposite ends of the base are arbitrarily close.

For each $R\ge\max\{A/2,M\}$ write $C_R(f)$ for the estimate in the formula above, now using that budget. Let $u$ be the smaller of the last two entries in that minimum. The value in each coordinate is the closest point in the interval
$$
 [\min\{p+t,u\},u].
$$
* [`OrbitRadius.Bounds.Fixed`](OrbitRadius/Projection.lean) describes these intervals simultaneously. The map fixes every metric satisfying all of them and takes every metric into them. [`OrbitRadius.Bounds.nearest`](OrbitRadius/Nearest.lean) compares the displacement entry by entry with that to **any** metric in this box. [`OrbitRadius.Bounds.nonexp`](OrbitRadius/Projection.lean) bounds the motion of each output entry by that of its input entry.
* [`OrbitRadius.Bounds.deformation`](OrbitRadius/Deformation.lean) treats the segment $H(f,s)=(1-s)f+sC_R(f)$. It stays in the realization space, preserves all matches of $f$, and stays in every error sublevel of budget $S\ge R$ containing $f$. It fixes the realizations in the box throughout and ends there.
* [`OrbitRadius.Bounds.joint`](OrbitRadius/Deformation.lean) proves the uniform bound $\|H(f,s)-H(g,v)\|_\infty\le\|f-g\|_\infty+R|s-v|$ in the form of entrywise inequalities with any common bound on the input differences. This gives the continuity needed for the common strong deformation retraction. Lean proves the estimates and identities directly. No topological library declaration of homotopy equivalence is asserted.

At the least feasible budget, the fixed realizations are optimal. This claim does **not** identify them with all optimal realizations. The same retraction works for the full optimal set and for the whole realization space.

## How the admissible matchings intersect

Let the base consist of two points at distance $t>0$. In the fixed image at budget $R\ge\max\{A/2,M\}$, take the subset carrying a particular isometry $g$. A nonempty finite list $g_i$ is carried together somewhere in that image if and only if
$$
 d(g_i x,g_j x)\le 2t\quad\text{for all }i,j,x.
$$
* [`OrbitRadius.Carries.clique`](OrbitRadius/TwoCopies.lean) proves necessity by the triangle inequality. [`OrbitRadius.Clique.bridge`](OrbitRadius/Clique.lean) gives a metric with every cross distance equal to $t+\min_i d(g_i x,y)$. After projection the matches remain. [`OrbitRadius.Bounds.nerve`](OrbitRadius/Nerve.lean) includes the full error bound and both directions. Equality at $2t$ is allowed.
* [`OrbitRadius.Bounds.cross_positive`](OrbitRadius/Nerve.lean) bounds every cross distance below by $\min(t,R)>0$. This matters because strict positivity alone need not be a closed condition. In the finite case each piece of the fixed set carrying one $g$ is a closed convex set in the space of distance matrices. Its intersection pattern therefore gives the homotopy type by the closed convex nerve theorem. See [Bauer, Kerber, Roll and Rolle, Theorem A](https://arxiv.org/abs/2203.03571v6). This last implication is outside the Lean proof.
* For every nontrivial finite group with a bi-invariant metric, [`OrbitRadius.GroupDecoration.realization`](OrbitRadius/GroupDecorationFinite.lean) constructs a patch with exactly the simultaneous left translations as isometries, with that exact metric as their maximum displacement distance. This includes the group law. Each displacement is bounded above on both layers and attained at every point of the first layer. The layers have different scales. An injective code of the group difference $x^{-1}y$ in the cross distances forces an isometry to act by the same translation on both layers. See [the full group](OrbitRadius/GroupDecoration.lean) and [the metric](OrbitRadius/GroupDecoration.lean). The singleton realization for the trivial group is a paper argument.
* [`OrbitRadius.GroupExamples.Relation.models`](OrbitRadius/GroupFaces.lean) encodes any reflexive symmetric relation on such a group that is invariant under left and right multiplication. With base distance $1/2$, the common-match condition for a list of translations is exactly pairwise adjacency. This includes every undirected Cayley graph on a nontrivial finite abelian group.
* [`OrbitRadius.GroupExamples.sphere_faces`](OrbitRadius/GroupSpheres.lean) uses $\mathbf Z/2\times \mathbf Z/(n+1)$ for every $n\ge 0$. The only forbidden pairs consist of both elements over a given second coordinate. Thus the nerve is the boundary of the $(n+1)$-dimensional cross-polytope, a sphere of dimension $n$. Lean proves the asserted face pattern. The identification with a sphere and the transfer to the full optimal set use the geometric argument.

## The error gap in every dimension

For the sphere examples with matching bound $t=1/2$, [`OrbitRadius.GroupExamples.sphere_gap`](OrbitRadius/GroupGap.lean) gives the face pattern together with $M=2$ and $A=5/2$. Hence the minimum error is $5/4$ for unrestricted answers and $2$ for realizations. The construction uses the same patch for the gap and the face pattern. The manuscript gives the argument throughout $1/2\le t<1$.

## A strict gap

For two base points at distance 1, take a two-point patch with distance 3. Either matching of the labels is an isometry. Here $p=0$, $q=M=3$, $T=1$ and $A=4$. Thus the best error with no matching constraint is 2. Requiring the estimate to admit one of the two matchings increases the error to 3.

[Exact finite tests](../../../computational/041-isometric-matchings/check.py) check the two constructions using integer and rational distances. Counts include repeated metrics. Only the specified integer grids are searched exhaustively. [Group examples](../../../computational/041-isometric-matchings/spheres.py) test the two-layer construction through dimension four and on the symmetric group on three letters. The tests do not prove the general claims.

## Reproduction

Use Python 3.10 or later, Git, Lean 4.36.0 and the matching `leanchecker`. From this directory run

~~~sh
lake exe cache get
python3 verify.py
~~~

The [manifest](lake-manifest.json) pins Mathlib. If a matching build already exists, set `RESEARCH_PACKAGES` to the absolute path of the Lake packages directory. The verifier rebuilds all local modules in an empty directory, checks every theorem constant for nonstandard axioms, emits [named reports](targets.json), then replays each module with Lean's kernel against its imports. It reuses the pinned Mathlib build. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. Use `PROOF_JOBS=2` to run two workers.
