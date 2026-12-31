# Linear-Size Filtrations for Vietoris–Rips Persistence in All Dimensions

The [combined theorem](Rips/Approximation.lean) gives an approximation of the Rips and intrinsic Čech filtrations of any nonempty finite metric space by one inclusion filtration with linearly many simplices, counted across all dimensions and scales. [The manuscript](../../../preprints/043-linear-rips/paper.pdf) gives the upper and lower bounds. A ball meeting $a$ blocks can contribute $2^a-1$ faces. The argument needs both a list of balls of linear size and control of the exponential, including its repeated contributions across scales.

## Interleavings on the small filtration

[**Rips.Lower.simultaneous**](Rips/Simultaneous.lean) selects the filtration before choosing the field and the degree. In every degree, including zero, its homology has dimension at most $104N$ at every scale. The same filtration gives both interleavings, including their naturality and composite identities, for the explicit factor in [Approximation](Rips/Approximation.lean). The bound on the total number of distinct nonempty faces is stronger than this per-scale dimension bound.

[Homology](Rips/Homology.lean) uses strictly increasing vertex lists for oriented simplices. A cycle acts on cochains by evaluation. [Finite coordinates](Rips/Coordinates.lean) and [the dimension estimate](Rips/Dimensions.lean) bound the dimension of the quotient by the number of faces. At degree zero the cycles are all zero-dimensional chains. The quotient uses the span of alternating boundaries inside the cycle space.

A vertex map need not preserve order. [Normalization](Rips/Normalize.lean) cones the normalized boundary of a tuple to its least vertex and fixes increasing tuples. This gives a [chain map](Rips/ChainAction.lean). The [prism identity](Rips/ContiguousAction.lean) makes contiguous maps agree on homology. Hence the inclusion of the small filtration into the enlarged one [induces a bijection](Rips/RetractHomology.lean) at each scale. [Transfer](Rips/Transfer.lean) uses the inverses on homology. The vertex retractions themselves need not commute with changes of scale.

[**Rips.Lower.optimal_interleaving**](Rips/InterleavingBound.lean) starts from an actual interleaving of either target with any persistence module satisfying the per-scale dimension cap. The two maps at scales $1$ and $c$ factor the structure map to $c^2$. The cycle and cocycle pairing forces the dimension lower bound directly over each field. The same witness metric works for every field and comparison module. This proof uses ordered simplicial homology throughout. Comparison with singular homology is outside its scope.

## Which balls need to be counted?

[**Rips.events**](Rips/Events.lean) constructs positive radii $r_0,\ldots,r_{m-1}$ with $m\le n^2$. For $i<j$ one has $2r_i\le r_j$. The first radius at least any given positive distance is at most twice that distance. The proof needs only the spacing and coverage inequalities. The number of radii is at most quadratic.

[**Rips.nets**](Rips/Nets.lean) uses any radii with these spacing and coverage properties. It selects at most $10n$ pairs $(z,j)$ of points and scale indices. For every $A\subseteq X$ with at least two points contained in a closed $r_i$-ball about a point of $X$, some selected pair satisfies $j\le i$ and $A\subseteq B_{2r_j}(z)$. The same list works for every such $A$ and every $i$. It need not list all balls or all pairs.

The [nested nets](Rips/NetFamily.lean) have covering radius $r_i/8$ and separation strictly greater than $r_i/8$. The [count](Rips/NetCharge.lean) records each net point at indices where it will not occur five or more levels later. There are at most five such occurrences per point. Each occurrence adds at most one nearby point which persists for five levels. Two such neighbors would violate separation at the later scale.

## Scores close to the maximum

Let $Y$ be a nonempty finite set, $d_y$ arbitrary integer offsets, $M,Q\ge1$ integers, $4|Y|\le2^Q$. Choose each integer height $a_y$ independently in $[0,MQ)$ with mass proportional to $2^{-\lfloor a_y/M\rfloor}$. Let $Z$ be the number of scores $a_y+d_y$ at least the maximum minus $k$, including ties. For $k\ge0$ integral, $k+1\le M$ and $p\ge8(k+1)/M$, [**Rips.pivot_tail**](Rips/PivotTail.lean) gives
$$
\Pr[Z>h]\le p^h\qquad(h=0,1,\ldots).
$$
The theorem is stated as an inequality of finite sums with the same positive normalizer.

Here is the [injection](Rips/Injection.lean). On $Z>h$, leave a maximizer unchanged and select $h$ other near-maximizers. For each selected coordinate add a positive multiple of $k+1$ up to $M$. These coordinates are now precisely the top $h$. Their old scores lie in an interval containing $k+1$ consecutive integers ending at the best unchanged score. Hence each old score is [uniquely determined](Rips/Decode.lean) by its residue modulo $k+1$. The [weight](Rips/Heights.lean) changes by a factor at most two per selected coordinate, while the extra block in the height range costs a factor at most two in total. The proof works with an arbitrary deterministic selection. It does not require random tie breaking.

For $z\ge1$ and $pz<1$, the [finite moment bound](Rips/Moment.lean) converts such a tail into $\mathbb E[z^Z]\le (1-p)z/(1-pz)$. Its hypotheses hold for any nonnegative finite weights satisfying the tail inequalities.

## One refinement versus the full filtration

The [geometric estimates](Rips/Cost.lean) use all the points of a parent as possible winners. The score uses the negative **floor** of the scaled distance plus the height. At a center $z$ a winner for a point at distance at most $2r$ must lie within $k=2\lceil2rL/R\rceil$ of the top score. When $0<r\le R$, taking $M=4096L$ and $p=(r/R+1/L)/128$ meets the requirements of the tail estimate. The [assignment](Rips/Winner.lean) moves each point in the parent a distance at most $4096QR$. Its number of distinct values on a ball intersected with that parent is bounded by the count of near-maximizers at the center, even if the center is outside the parent. The paper and Lean use the same rule for these scores.

[**Rips.family**](Rips/Family.lean) is a conditional step from one parent to all the parents in a partition. For any finite family of tests, the assumption permits one choice on one parent controlling an arbitrary nonnegative weighted sum of powers of the numbers of new parts it meets. Weights may depend on the other parents. The conclusion supplies one refinement controlling the sum over the whole partition. This is not a simultaneous bound on the individual tests.

[**Rips.split**](Rips/Split.lean) discharges the one-parent requirement via a [weighted choice](Rips/Choice.lean) and the [local bound](Rips/Local.lean). Let $g$ label a partition of a finite metric space. Suppose $L,Q\ge1$, $4|X|\le2^Q$ and $R>0$. Let $U_j\subseteq B_{2r_j}(x_j)$ be a finite family with $0<r_j\le R$. Write $p_j=(r_j/R+1/L)/128$ and $F(e)=8(1-e)/(1-8e)$. For arbitrary $e_j\ge0$ with $16(e_j+p_j)\le1$ there is one map $f$ with
$$
 g(f(y))=g(y),\qquad d(y,f(y))\le4096 QR,\qquad
 \sum_j F(e_j)^{|f(U_j)|}\le \sum_j F(e_j+p_j)^{|g(U_j)|}.
$$
The existential choice controls this sum across all parents. It does not specify a running time for finding $f$.

## Summing the scalar bounds and counting active faces

In [**Rips.sum_env_le**](Rips/Budget.lean) take $m$ event radii as above, $1\le L$ and $m^2\le L$. For $i\le t$ put $e_{i,t}=\sum_{j\ge t}(r_i/r_j+1/L)/128$. The total $\sum_{t\ge i} e_{i,t}$ is at most $5/128$ and $\sum_{t\ge i}(F(e_{i,t})-8)\le5$. Thus the scalar cost of keeping a fixed witness active is bounded independently of the number of events. This is a numerical inequality for all the radii, before choosing any partitions.

At a single event, [**Rips.nonsing_le**](Rips/Covers.lean) bounds the sum of $4^{|s|}$ over distinct projected faces $s$ with at least two vertices by the sum of $8^{|\pi(U)|}-8$ over the witnesses in use. A ball with one image therefore incurs no cost. For nested partitions the [least representatives](Rips/Representatives.lean) commute in both orders, giving the coarser projection. The total number of old representatives that cease to represent their own block is at most $n$.

For a set $S$ of unprocessed events, [**Rips.stage**](Rips/Stage.lean) refines at $a=\max S$. A test set with witness radius $r_i$ and target index $t\in S$, $i\le t$, uses the sum of the parameters over $j\in S$ with $j\ge t$. [Removing $a$](Rips/Residue.lean) subtracts one term, so the local bound applies with a different remaining sum for each test. This is the recursion step for a simultaneous choice across scales.

## One hierarchy for every witness and target scale

[**Rips.cascade**](Rips/Cascade.lean) assigns a witness index $i_j$ and a target index $t_j\ge i_j$ to each test set $U_j\subseteq B_{2r_{i_j}}(x_j)$. The tests may repeat a ball with several target indices. All targets lie in the selected event set $S$. Under the spacing, cardinality and parameter conditions above, there are maps $f_t$ with [nested fibers](Rips/Layers.lean) on $S$, each preserving the blocks of the starting partition $g$ and moving points by at most $4096 Qr_t$. They satisfy
$$
 \sum_j 8^{|f_{t_j}(U_j)|}\le \sum_j F\left(\sum_{a\in S,\ a\ge t_j}(r_{i_j}/r_a+1/L)/128\right)^{|g(U_j)|}.
$$
The sum on the left uses each test's own target time. When the largest index is removed, the terms with target equal to it have reached base eight. The induction only carries the other terms forward.

[**Rips.charges**](Rips/Charges.lean) starts from the constant partition of a nonempty space. For any finite list $D$ of distinct point-index pairs $(x,i)$, take all tests $U_{(x,i),t}=B_{2r_i}(x)$ with $t\ge i$. This gives one hierarchy satisfying
$$
 \sum_t\sum_{(x,i)\in D,\ i\le t}\left(8^{|f_t(B_{2r_i}(x))|}-8\right)\le 5|D|.
$$
Each ball contains its center, so it has a single image at the constant partition. This permits subtracting eight from each term in the comparison and then summing the scalar excesses. The conclusion is an aggregate bound. The same hierarchy need not spend at most five on each ball separately.

## The faces introduced by inclusions

[**Rips.full_bound**](Rips/Size.lean) takes any finite sequence of maps $f_i$ on an ordered finite metric space with nested fibers. Let $\pi_i$ send each point to the least element in its fiber and let $K_i$ consist of the nonempty faces spanned by the images of the closed $r_i$-balls. The [full collection](Rips/Full.lean) includes all vertices, every $K_i$, and all nonempty subsets of $s\cup\pi_i(s)$ for each old face $s$ in $K_{i-1}$, taking singletons before the first event. Then
$$
 |\mathrm{full}|\le4n+2\sum_i\sum_{s\in K_i,\ |s|\ge2}4^{|s|}.
$$
A [transition](Rips/Records.lean) adds at most $4^{|s|}-1$ faces from $s$. Unchanged singletons are already present, and changed ones cost at most three faces each. This counts faces, without asserting the storage cost of their vertex lists or boundary matrices.

## Total size for arbitrary finite metrics

[**Rips.linear**](Rips/Linear.lean) takes a nonempty linearly ordered finite metric space of size $n$ and any event sequence with the spacing and coverage properties above. For any positive integer $Q$ satisfying $4n\le2^Q$, there are projections $\pi_i$ that compose in either order to the coarser projection. Each fiber at radius $r_i$ has diameter at most $8192Qr_i$. The entire collection of faces, including all transition faces, has cardinality at most $104n$.

The order fixes the labels of representatives. It imposes no compatibility condition with distances. The construction chooses $L=m^2+1$, sufficient even for the quadratic event bound. The list of at most $10n$ witness balls costs at most $50n$ in aggregate. The size estimate then gives $4n+2(50n)=104n$. The result does not require an a priori bound on the ratio between largest and smallest positive distances.

## From consecutive projections to faces at every scale

[**Rips.F_mono** and **Rips.F_down**](Rips/Filtration.lean) give an increasing family of collections of nonempty faces closed under nonempty subfaces. It starts with singletons and includes the active faces and the transition faces for events at or below the current scale. Assume the radii are positive and strictly increasing, and the projections compose in either order to the coarser projection. [**Rips.F_project**](Rips/Filtration.lean) maps each face at an event into the active complex at that event. [**Rips.F_contiguous**](Rips/Filtration.lean) states that at every scale at or after event $i$, for every face $s$ present at that scale, the union of its images immediately before and at $i$ is a face there. It includes faces introduced after $i$.

The comparison uses [**Rips.Hull**](Rips/Last.lean). At time $t$ this consists of all nonempty sets whose projections at the last event at or before $t$ are active faces. Before the first event use the identity and singletons. For positive strictly increasing radii with the first-event property above, [**Rips.hull_lower**](Rips/Sandwich.lean) puts every nonempty set contained in a closed $t/2$-ball with center in $X$ into this collection. If every projection fiber at event $i$ has diameter at most $D r_i$ with $D\ge0$, [**Rips.hull_upper**](Rips/Sandwich.lean) bounds the diameter of any face in this collection by $(2D+2)t$ for $t\ge0$. This comparison uses a separate collection. A direct inclusion of every Rips face in the small filtration would defeat the size bound.

## Comparing the two geometric realizations

[**Rips.retracts**](Rips/Inclusion.lean) puts the small filtration inside the comparison filtration at every time. The current projection maps back. On the larger complex, the composite is contiguous to the identity. On the smaller one it is joined to the identity by a [finite chain](Rips/Contiguous.lean) of contiguous maps. The two assertions have different proofs.

[Geometric realization](Rips/Realize.lean) uses nonnegative real coordinates summing to one with support in a face. A vertex map sends a vector to the sums of its coordinates on the fibers. For contiguous maps, the line segment between the two images of a point lies in a common simplex. [The resulting homotopies](Rips/Homotopy.lean) make the [inclusion a homotopy equivalence](Rips/Realized.lean) at each time. [**Rips.embed_natural**](Rips/Realized.lean) proves commutation for the inclusion maps. There is no need to make the chosen inverse maps commute strictly across times.

## One filtration for both targets

[**Rips.all_vertices**](Rips/Supplement.lean) states explicitly that both filtrations retain every singleton at all nonnegative times. At scale zero the comparison complex consists of isolated vertices. A homotopy to a map through the smaller complex cannot move a vertex to another one, since its coordinate could then take an intermediate value. Monotonicity carries this to later scales.

[**Rips.approximation**](Rips/Approximation.lean) applies to every nonempty finite metric space $X$ of size $n$. It chooses an order internally. Write $Q=\lceil\log_2(4n)\rceil$ and
$$
 c=\sqrt{32768Q+4}.
$$
There are increasing families $K,H$ of simplicial complexes on $X$ and a set $S$ of at most $104n$ nonempty faces containing every $K(t)$. The inclusion $K(t)\subseteq H(t)$ induces a homotopy equivalence on realizations for every $t$. For each $t\ge0$, the same $H$ satisfies
$$
 \mathrm{VR}(t)\subseteq \check C_X(t)\subseteq H(ct),
 \qquad
 H(t)\subseteq\mathrm{VR}(ct)\subseteq\check C_X(ct).
$$
Here the Rips parameter bounds the diameter and the intrinsic Čech parameter bounds the radius of a closed ball centered in $X$. The change of variable $u(t)=2t/c$ balances the two inclusions since $c^2=2(2D+2)$ with $D=8192Q$.

These are statements about face sets, continuous maps and homotopies. Applying a homotopy-invariant functor identifies the two small-to-large inclusion diagrams up to natural isomorphism and gives the usual persistence comparison. The formal theorem stops before that functorial deduction. The small complex need not itself contain the Rips complex at an enlarged parameter.

The bound counts distinct nonempty faces of the small inclusion filtration. It does not bound the size of the comparison filtration. The proof does not require a size bound on the latter. The upper bound modules do not establish running times or lower bounds.



## Detecting labels at a larger scale

[**Rips.Lower.greedy**](Rips/Greedy.lean) starts from [a path with zero labels](Rips/PathStart.lean). Given natural numbers $d,g,n$ with $2(4(d+1)+1)^g<n$ and a list of $dn$ elements of an additive commutative group, there is a symmetric labeled graph on $n$ points realizing every listed label as an oriented edge. Each pair is connected by a walk of label zero and every closed walk of length at most $g$ has label zero. The condition is on labels of closed walks. The statement allows repeated vertices and does not require graph girth greater than $g$.

A [ball count](Rips/GraphBall.lean) gives two vertices of degree less than $4(d+1)$ separated by more than $g$ steps. Inserting a new edge in both directions with opposite labels [preserves the short-loop condition](Rips/Chord.lean). The proof handles repeated visits to the new edge directly.

Use [the shortest-path metric](Rips/RouteMetric.lean) and choose a label of a shortest path for each ordered pair. By [**Rips.Lower.short_eq**](Rips/RouteMetric.lean), any route of length at most $g/2$ has this same label. By [**Rips.Lower.cocycle**](Rips/RouteMetric.lean), these labels add on triangles of perimeter at most $g$.

[**Rips.Lower.uniform_graph**](Rips/PeriodGraph.lean) applies the construction using integer labels. For integers $s≥1$ and $d≥0$, take
$$
 2(4(d+1)+1)^{6s}<n.
$$
It supplies a metric on $n$ labels and $dn$ functions on ordered pairs. On any triangle of diameter at most $2s$ each function adds along successive edges, since the perimeter is at most $6s$. The [period data](Rips/Pairing.lean) include $dn$ linear tests supported on edges of length at most one. The tests vanish on differences of vertex potentials. Their evaluations on the functions give the identity matrix. The same metric works over every coefficient field. The labels are integer vectors. Only the final evaluations use the field.

## Ordered simplices and product tests

A [cochain](Rips/Cochain.lean) can be evaluated on lists of vertices. In degree $q$, only lists of length $q+1$ belonging to the complex matter. The coboundary deletes entries with alternating signs. A [pairing](Rips/Pairing.lean) in degree $q$ consists of functions closed on lists of diameter at most $r$, and linear tests supported on strictly increasing lists of diameter at most one. Each test kills all coboundaries, and evaluation against the functions gives the identity matrix. These conditions let one use only the classes which survive between the two scales.

To pass from periods to the degree-one tests, read an edge in increasing order with its orientation sign. Repeated endpoints contribute zero. For a product with the maximum metric, [the prism operator](Rips/Prism.lean) takes a cochain to its alternating evaluation on the simplices between two copies of a list. The coboundary identity includes the difference of the two endpoint evaluations. An [ordered cup product](Rips/Cup.lean) uses the label of the first edge in the first coordinate and the remaining list in the second coordinate. All terms in its prism evaluation except the first vanish because a stationary edge carries label zero.

Equip the vertices of a product with lexicographic order. [**Rips.Lower.ordered_prism_support**](Rips/OrderedPrism.lean) shows that an increasing edge and an increasing list give only increasing simplices in the prism. The [product pairing](Rips/Cross.lean) combines a family of periods with a degree $q$ pairing. It has degree $q+1$ and is indexed by the Cartesian product. To kill a coboundary, first apply the prism identity. The test on the second factor kills its coboundary term. What remains is a difference of endpoint values, which the loop on the first factor kills. On cup products the two evaluation matrices multiply entry by entry at the respective indices.

[**Rips.Lower.powers**](Rips/Powers.lean) gives a metric space on $n^q$ points for each positive integer $q$ under the same hypotheses on $n,d,s$. For every coefficient field it admits a pairing of size $(dn)^q$ in degree $q$ at radius $2s$. The metric, vertex order and index set are fixed before the field. [Transport along a retraction](Rips/Pull.lean) uses maps $u:Y\to X$ and a strictly increasing $v:X\to Y$, both of Lipschitz constant at most one, with $u\circ v=\mathrm{id}_X$. Pull the cochains back along $u$ and evaluate the tests on images under $v$.

[Cohomology in a fixed vertex order](Rips/Cohom.lean) is a quotient of two submodules. Representatives are functions on all lists, with the cocycle condition imposed only on admissible lists of length $q+2$. A representative gives zero in the quotient when its values on admissible lists of length $q+1$ agree with a coboundary. In particular the quotient forgets arbitrary extensions away from those lists. The restriction map for nested admissibility predicates goes from the larger complex to the smaller one.

[**Rips.Lower.Pairing.factor_bound**](Rips/RankBound.lean) concerns any nested list predicates $S\subseteq T$ satisfying two diameter conditions. Every strictly increasing list of diameter at most one belongs to $S$, and every list in $T$ has diameter at most $r$. Suppose the restriction from the degree $q$ cohomology of $T$ to that of $S$ factors linearly through a finite-dimensional space $V$. Evaluating the restricted classes by the tests gives an identity matrix, so $\dim V$ is at least the size of the pairing. [**Rips.Lower.Pairing.rank_bound**](Rips/RankBound.lean) states the corresponding cardinal rank bound for the image of restriction.

[**Rips.Lower.padded**](Rips/Pad.lean) works for every $N\ge n^q$. For a nonempty space $X$ from the product construction, keep $X\times\{0\}$ in $X\times\mathbb R$ and add points $(x,j)$ at one fixed $x$ and distinct positive integers $j$. The projection to $X$ and the original inclusion both have Lipschitz constant at most one. Put the old vertices in their original order before the new ones. Transporting the pairing preserves its size and its two scales.

## The lower bound between two arbitrary intermediate families

[**Rips.Lower.lower_bound**](Rips/LowerBound.lean) takes natural numbers $n,d,s,q,N$ with $s,q\ge1$, $2(4(d+1)+1)^{6s}<n$ and $N\ge n^q$. It gives an $N$-point metric space $Y$ such that, for every field and every pair of face families satisfying
$$
 \mathrm{VR}_Y(1)\subseteq S\subseteq T\subseteq \check C_Y(s),
$$
the map from degree $q$ cohomology on strictly increasing lists of $T$ to that of $S$ has rank at least $(dn)^q$. Every finite-dimensional vector space through which that map factors has dimension at least $(dn)^q$. The same example applies to both target filtrations because the choice of $S,T$ is made after the metric is fixed. The formula applies to arbitrary face families using the given quotient. A topological interpretation requires simplicial complexes.

## How large must the factor be?

[**Rips.Lower.optimal**](Rips/Optimal.lean) uses natural numbers $C,q$ with $q\ge1$ and
$$
 B=(4(2(C+1)+1)+1)^{6q},\qquad N\ge B^2.
$$
There is an ordered $N$-point metric space with this property for every coefficient field and every real $c\ge1$. For either of the two filtrations, if restriction in degree $q$ from $c^2$ to $1$ factors linearly through a space of dimension at most $CN$, then
$$
 c^2>\lfloor\log_B N\rfloor-1.
$$
The [integer estimates](Rips/ScaleLog.lean) give $s=\lfloor\log_B N\rfloor-1$ and an $n$ satisfying the hypotheses above with $d=2(C+1)$ and $N<(2n)^q$. They imply $(dn)^q>CN$. If $c^2\le s$ the factorization would contradict the lower bound.

Here an admissible list is strictly increasing in a fixed vertex order, and its set of entries is a face or the list is empty. In positive degree on a simplicial complex the quotient is the usual cohomology computed from oriented simplices. The restriction goes from the later scale to the earlier one. The article obtains this factorization by duality. The formal argument also gives a direct proof on homology. Asymptotic notation is interpreted in the article. The constant in the upper bound is not asserted to be sharp.

## Reproduction

Use Python 3.10 or later, Git, Lean 4.36.0 and the matching `leanchecker`. From this directory run

~~~sh
lake exe cache get
python3 verify.py
~~~

The [manifest](lake-manifest.json) pins Mathlib. If a matching build already exists, set `RESEARCH_PACKAGES` to the absolute path of the Lake packages directory. The verifier rebuilds all local modules in an empty directory, checks every theorem constant for nonstandard axioms, emits [named reports](targets.json), then replays each module with Lean's kernel against its imports. It reuses the pinned Mathlib build. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. Use `PROOF_JOBS=2` to run two workers.

[Finite examples](../../../computational/043-linear-rips/) · [Article](../../../preprints/043-linear-rips/paper.pdf) · [Kernel replay and axiom reports](lean-check.log)
