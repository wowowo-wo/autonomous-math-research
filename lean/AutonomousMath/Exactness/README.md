# Exactness from finite subspaces

[**Exactness.global_kernel**](Exactness/Global.lean) works on any metric space $X$. Suppose each finite subset $F$ admits a probability vector at each of its points. The vector at $x$ is supported on points in $F$ within distance $S$ of $x$. For any two points at distance at most $R$, the vectors differ by at most $ε$ in total variation. Then there are probability vectors on $X$ with the same $R$ and $ε$ and support radius $2S$. No uniform bound on the sizes of the balls or separability hypothesis enters the proof. Vectors on $F$ are encoded by zero extension, and only the rows indexed by $F$ have to meet the test.

The [set version](Exactness/Global.lean), `Exactness.patch`, allows a separate support set $C_x$ for every row and a separate bound for each ordered pair. The resulting row at $x$ can use indices $y$ with $C_x∩C_y≠∅$. The factor two comes from applying the triangle inequality to intersecting balls.

## Why the radius doubles

In the [countable example](Exactness/Threshold.lean) the vertices $a_i$ form a clique. The other vertices $b_i$ are pairwise nonadjacent and $b_i$ is adjacent to $a_j$ precisely for $j≥i$. Distinct vertices have distance one when adjacent and two otherwise.

- [`Exactness.Threshold.local_rows`](Exactness/Threshold.lean) uses a largest available clique index in a finite set. Its vertex covers the entire nontrivial component at radius one. Isolated vertices use themselves. The error at scale one is zero.
- [`Exactness.Threshold.obstruction`](Exactness/Threshold.lean) rules out any global support radius below two, even with total variation error $ε<1/2$ at scale one. A finite set carrying more than $2ε$ of the mass at $a_0$ has positive mass at every $b_n$, by the two steps through $a_n$. This is impossible when $n$ exceeds every index in that finite set.

In fact [`Exactness.Threshold.total_loss`](Exactness/TotalLoss.lean) gives the sharp error threshold **one**. Suppose a common bound $ε<1$ works on adjacent pairs. Given a finite set of indices, choose a leaf beyond all their levels. Its distribution gives mass greater than $(1+ε)/2$ to some finite set disjoint from the old one. Every sufficiently late clique vertex is adjacent to that leaf, so its row assigns more than $(1-ε)/2$ to this new set. Iteration forces a row to have mass greater than one.

## Restriction to finite sets

[`Exactness.finite_kernel`](Exactness/Restrict.lean) maps the measure at each point of a nonempty finite subset to that subset by a nearest-point choice. The **same map** works for all rows. A center within $S$ of the original row index moves by at most $S$ and taking preimages preserves the comparison of the rows. The resulting finite tests therefore have radius $2S$ at unchanged scale and error. The empty subset has no rows to test.

## From finite probabilities to probabilities on an arbitrary index set

A sequence of uniform probabilities on ever larger initial segments of the integers tends to zero at each point. Recording just those limits would lose the entire mass.

1. [`Exactness.compact`](Exactness/Compact.lean) takes a common ultrafilter limit over the finite sets of rows. It keeps a coordinate for every subset of the space. The result for each row is a [finitely additive probability](Exactness/Charge.lean), called a charge. For row $x$ the prescribed set $C_x$ still has mass one. The inequality $μ_x(A)≤μ_y(A)+δ(x,y)$ holds for all sets $A$, with the same error for each pair as on the finite sets.
2. [`Exactness.atomize`](Exactness/Atomize.lean) chooses one well-order of the sets $C_i$ for all rows. For each row, the weight at $i$ is the [infimum of the mass left in $C_i$](Exactness/Residual.lean) after removing finitely many earlier sets. A row at $x$ assigns zero to $i$ whenever $C_x$ and $C_i$ are disjoint.
3. Why do the weights sum to one? The [finite estimates](Exactness/FiniteCut.lean) bound every finite partial sum by one and transfer the comparison of two charges to any finite set of indices. In the other direction [`Exactness.recovered`](Exactness/Recover.lean) proves by well-founded induction that an upper bound on partial sums up through $i$ bounds the mass of each finite union up through $i$. Applying this to $C_x$ gives the missing lower bound.
4. [`Exactness.Close.l1`](Exactness/RowMass.lean) and [`Exactness.Close.of_l1`](Exactness/RowMass.lean) translate between the finite-set comparison with error $δ$ and the bound $2δ$ on the sum of absolute differences of the two probability vectors.

## Exactness and finite support

[`Exactness.exact_iff_tests`](Exactness/Trim.lean) quantifies over every positive scale and every positive error. For each such pair the radius in the finite tests must be uniform over all finite subsets. [`Exactness.exact_iff_partitions`](Exactness/Trim.lean) permits an arbitrary common index set for the probability vectors and a uniform diameter bound on each coordinate's nonzero set.

[`Exactness.Exact.simplicial`](Exactness/Simplicial.lean) gives a kernel whose rows have finite support. It starts at half the prescribed error and trims each row at a quarter of that error. There is no assertion of a uniform bound on the cardinalities. The [sharp example](Exactness/Sharp.lean) for the support **radius** concerns a single scale with specified errors.

## A single estimate for every pair in a ball

[`Exactness.Exact.oscillation`](Exactness/Oscillation.lean) gives a new kernel of finite-support probability rows $q_y$ for any $R,ε>0$. For every center $x$ there is a nonnegative function $e_x$ with sum at most $ε$ such that

$$
|q_y(i)-q_z(i)|≤e_x(i)
\quad (y,z∈ B[x,R],\ i∈I).
$$

The [definition](Exactness/Consequences.lean) bounds all finite partial sums of $e_x$. This controls all coordinates with a common budget even when different pairs give large differences in different coordinates. For $ε<1$, some coordinate must stay positive on the whole ball. If every coordinate vanished somewhere, each weight at $x$ would be bounded by its own error and the total mass could not be one.

- Use a first kernel with small variation at scale $R$. Choose the second one at a scale enclosing the first kernel's supports. Take a [weighted median](Exactness/Median.lean) of each coordinate of the second kernel, using the first as weights.
- The [common estimate](Exactness/Envelope.lean) and the [realization of the medians](Exactness/Centers.lean) control the coordinates before [normalization](Exactness/Scale.lean). The comparison uses finite sums of errors, with no factor for the number of points in a ball.
- [`Exactness.exact_iff_CDV`](Exactness/Paracompact.lean) treats two flags independently. The first requires each row to be finitely supported. The second requires every closed ball of radius $1/η$ to lie in the positive set of a single coordinate. In all four versions each $η>0$ admits a partition with uniformly bounded carriers and $ℓ^1$ differences at most $η d(x,y)+η$.

## Uniform weights on each support

For [barycentric partitions](Exactness/Barycentric.lean) every row is uniform on a nonempty finite set. Its cardinality can depend on the point. [`Exactness.Barycentric.oscillation`](Exactness/Barycentric.lean) controls whole balls while retaining this requirement. Each median is attained, so its positive values can be compared with the positive weight at the center. [Rounding the support](Exactness/Uniform.lean) before normalization gives uniform weights again.

[`Exactness.strong_iff`](Exactness/Barycentric.lean) says that in this barycentric class one can impose the ball condition without changing the class of spaces. It does not assert that arbitrary exact spaces have strong property A. The two applications concern [Problems 4.7 and 5.1](https://arxiv.org/abs/1208.2864v3). The original questions and the translation between closed balls, strict inequalities and Lebesgue numbers are discussed in the manuscript.

## Relation to Yu's property A

[`Exactness.Yu`](Exactness/Yu.lean) uses nonempty finite sets $A_x$ in $X×ℕ$ with a common bound on the distance of their first coordinates from $x$. At any prescribed scale one can make the size of the symmetric difference of the two sets at nearby points at most an arbitrarily small multiple of the size of the intersection. The radius can depend on the scale and error.

[`Exactness.Yu.barycentric`](Exactness/Yu.lean) and [`Exactness.Barycentric.yu`](Exactness/Yu.lean) implement the comparison with barycentric partitions without a ball requirement. The conversion uses [uniform laws](Exactness/UniformSet.lean), [variation estimates](Exactness/LawNear.lean) and [relabeling](Exactness/Packing.lean). This is the comparison in Cencelj, Dydak and Vavpetič, Proposition 3.6. [`Exactness.yu_iff_strong`](Exactness/Yu.lean) combines that comparison with the ball construction above.

## Reproduction

Use Lean 4.36.0 and the dependencies pinned in [lake-manifest.json](lake-manifest.json). After fetching the pinned dependencies and building their libraries or downloading the matching Mathlib cache, run the following here.

```sh
python3 verify.py
```

To reuse an existing build of the same dependencies, set `RESEARCH_PACKAGES` to its Lake packages directory. The [verifier](verify.py) compiles the local proofs in an empty directory, checks all local theorem constants for dependencies beyond `propext`, `Quot.sound` and `Classical.choice`, prints [named axiom reports](targets.json) and replays each module with Lean's kernel. See the [recorded output](lean-check.log).
