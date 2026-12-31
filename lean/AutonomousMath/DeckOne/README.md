# Counting Graphs from Lists of Vertex Neighborhoods

[Paper](../../../preprints/039-vertex-neighborhoods/paper.pdf) · [Theorem index](../../CONTENTS.md) · [Kernel replay and axiom reports](lean-check.log) · [Finite checks](../../../computational/039-vertex-neighborhoods/)

## The maximum number of isomorphism classes

The paper uses the graph induced by the neighbors of a vertex. [Chart.lean](DeckOne/Chart.lean) includes the vertex as a marked universal root. Removing that root recovers the graph on the neighbors, and adding a new universal root reverses the operation.

[Extremum.lean](DeckOne/Extremum.lean) defines `DeckOne.maximum n d a` for connected simple graphs of order $n$ and maximum degree at most $d$.

- `true` requires a bijection between vertices and cards of the input, including repeated cards.
- `false` permits each vertex to use any matching entry of one list of at most $n$ cards. Entries may go unused.

Put $m=\lfloor n/2\rfloor$, $k=\min(d-2,\lfloor m/2\rfloor)$ and $H(x)=-x\log x-(1-x)\log(1-x)$. For every $\epsilon>0$, [`DeckOne.uniform_entropy`](DeckOne/Leading.lean) supplies one $N$ such that for every $n\ge N$, every integer $3\le d\le n$ and both inputs, the maximum $M$ satisfies

$$
|\log M-m^2 H(k/m)|\le \epsilon m^2 H(k/m).
$$

Lean uses natural logarithms. Dividing both sides by $\log 2$ converts both the count and entropy to bits. The case $d=n$ imposes no restriction beyond simplicity.

[`DeckOne.extremal`](DeckOne/Sharp.lean) proves attainment and finite two-sided estimates for $n\ge6$ and $3\le d\le n$. The reference count is $\binom{m}{k}^m$. [`DeckOne.relative_error`](DeckOne/Leading.lean) bounds the absolute error on the log scale by twice the logarithm of the explicit [loss factor](DeckOne/Loss.lean).

Theorem 1.1 uses the sharper one-sided errors in [`DeckOne.finite_entropy`](DeckOne/Leading.lean). The lower error in natural logarithms is at most $7n\log(d+1)$. The upper error is at most the smaller of $300nd\log 2$ and $300n(\lfloor\sqrt n\rfloor+1)\log n$.

## Labeled graphs and stability

The following bounds hold for a fixed list of at most $n$ types on a fixed vertex set. They allow disconnected graphs.

* [`DeckOne.list_count`](DeckOne/Upper.lean) bounds the size of a family of distinct graphs with at most $b$ edges each, for $n\ge6$. The bound is `overhead n` times $\sum_{i=0}^b\binom{\lfloor n^2/4\rfloor}{i}$.
* [`DeckOne.list_cover`](DeckOne/Structure.lean) covers a family by at most `overhead n` cells when $n\ge12$. A cell fixes all pairs outside a set $U$. It admits a cut for which the number $s$ of internal pairs in $U$ satisfies $2s+4|U|\le n^2$.
* [`DeckOne.list_tail`](DeckOne/Tail.lean) applies when every cut of every graph leaves at least $h$ internal edges and $n\ge12$. Multiplying the family size by $2^{\lfloor h/100000\rfloor}$ gives at most $2^{\lfloor n^2/4\rfloor}$ times the product of [`overhead n`](DeckOne/Upper.lean) and [`fees n`](DeckOne/Deviation.lean).
* [`DeckOne.weighted_tail`](DeckOne/Weighted.lean) controls the edge budget and the distance to bipartite graphs simultaneously. The formal statement uses positive integers $x\le y$ and $q=\lfloor n^2/4\rfloor$. For at most $b$ edges it bounds $2^{\lfloor h/400000\rfloor}K x^b y^q$ by $DA(x+y)^q y^b$, with $K$ the number of realizations, $D$ the overhead and $A$ the fees above. The optimization giving the entropy expression in Theorem 1.2 is in the paper.
* [`DeckOne.degree_tail`](DeckOne/Weighted.lean) gives a finite integer estimate under a degree bound. The asymptotic consequences in the introduction are paper arguments.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib). From the repository root run

~~~sh
python3 verify.py 039 --lean /path/to/lean
~~~

The verifier builds the sources in an empty directory, replays the modules with `leanchecker` and checks the axioms of the listed declarations. [Main.lean](DeckOne/Main.lean) imports the full library. See the [AI disclosure](../../../AI_DISCLOSURE.md) for the status of human review.
