# Entropy and Bounded Cutoff Windows for Nonbacktracking Walks on Ramanujan Graphs

[Manuscript](../../../preprints/044-nonbacktracking-windows/paper.pdf) · [Examples](../../../computational/044-nonbacktracking-windows/) · [Build log](lean-check.log)

## Adjacency eigenvalues and counting time

[Theorem 1.1](../../../preprints/044-nonbacktracking-windows/paper.tex) is formalized as [`Entropic.ramanujan_window`](Entropic/Ramanujan.lean). A single positive integer window works for all finite simple graphs of the specified regular degree and all nonempty directed starting sets. The center is exactly [the floor of the base-$(d-1)$ logarithm](Entropic/CountingTime.lean) of $dN/|E|$. Lean writes the early-time condition as $t+b\le j$ so it is empty when $j<b$.

[`AdjacencyBound`](Entropic/Adjacency.lean) tests every real $\mu$ with a nonzero vector $f$ satisfying $\sum_x f(x)=0$ and $Af=d\mu f$, where $A$ is Mathlib's adjacency matrix. This formulation removes one constant direction and retains any further eigenvectors of eigenvalue $1$ for normalized adjacency. The [restriction to the mean-zero subspace](Entropic/MeanZero.lean) is symmetric. Its [orthonormal eigenbasis](Entropic/Diagonal.lean) gives the squared-norm bound from $|\mu|\le r$ and the quadratic-form bound from $\mu\le r+\delta$. No ordering of the full adjacency spectrum is required.

[Theorem 1.2](Entropic/GraphEntropy.lean) uses the one-sided bound with $\delta\ge0$ and gives the loss $C_d(1+j\delta)$. [`graph_directed_entropy`](Entropic/Ramanujan.lean) gives the uniform directed entropy bound at every time from the counting time onward for $\mu\le r$.

## The information tail of an arbitrary directed-edge law

[`Entropic.graph_profile`](Entropic/GraphProfile.lean) proves Theorem 5.1 from the two adjacency eigenvalue bounds on mean-zero functions. Its input is a probability law $f$ on Mathlib’s `SimpleGraph.Dart`. [Extending this law by zero](Entropic/DartLaw.lean) puts it in the ordered-pair coordinates used by the walk without changing the distribution of the information variable.

For $n=dN$ and $q=d-1$, [`informationTail f q n u`](Entropic/Information.lean) is the mass of the event $\log_q(n f(X))>u$ when $X$ has law $f$. Zero atoms contribute nothing. Positive atoms at equality are excluded. At $u=t+\log_q(1/\varepsilon)$ this is the mass strictly above $q^t/(n\varepsilon)$, and at $u=t-A$ it is the mass strictly above $\exp((t-A)\log q)/n$. Thus [the comparison on atom sizes](Entropic/Comparison.lean) gives both information-tail inequalities with the same $C_{d,\gamma}$ for every graph, law, time and tolerance in the theorem.

## Main theorem for all directed starting sets

[**Entropic.all_edges**](Entropic/AllEdges.lean) treats a nonempty set $E$ of directed edges, with no restriction on its size. In a finite simple $d$-regular graph with $N$ vertices the state space has $dN$ elements. The initial law is uniform on $E$. At every step choose uniformly from the $q=d-1$ continuations other than the reverse edge. Write $D_t$ for total variation at time $t$ from the uniform law on the whole directed-edge space.

Fix $q\ge2$ and $\varepsilon>0$. One nonnegative integer $b$ works for all graphs satisfying the absolute Ramanujan bound below, all nonempty $E$ and all integers $j\ge0$ with $|E|q^j\le dN\le |E|q^{j+1}$. For every integer $t\ge0$,
$$
t+b\le j\implies D_t\ge1-\varepsilon,\qquad
j+b\le t\implies D_t\le\varepsilon.
$$
If $j<b$, the first implication has no admissible time. This estimate gives a cutoff statement along families where the center tends to infinity. A start uniform on the entire state space is already stationary.

The [entropy estimate for every starting size](Entropic/AllKL.lean) needs only the upper spectral bound. Once $dN\le |E|q^{s+1}$ the deficit from $\log(dN)$ at time $s$ is bounded by a constant depending only on $q$. When $|E|>N$, the initial entropy is $\log |E|$ and the deficit is at most $\log d$ from the start. When $|E|\le N$, choose the last $i\le s$ with $|E|q^i\le N$ and apply the directed entropy estimate below.

## The vertex scale

[**Entropic.bounded_window**](Entropic/Window.lean) concerns the uniform start on a nonempty set $E$ of directed edges of a finite simple regular graph with $N$ vertices and degree $d=q+1\ge3$. The state at time zero is the chosen directed edge. One step advances from $(x,y)$ to $(y,z)$, where the neighbor $z\ne x$ is chosen uniformly. Write $D_t$ for total variation from the uniform law on the $dN$ directed edges.

For every $q\ge2$ and $\varepsilon>0$ there is a single integer $b\ge0$ that works for every such graph satisfying the absolute Ramanujan bound and every $E$ and nonnegative integer $j$ with
$$
 |E|q^j\le N\le |E|q^{j+1}.
$$
For every integer $t\ge0$,
$$
 t+b\le j\implies D_t\ge 1-\varepsilon,\qquad
 j+b\le t\implies D_t\le\varepsilon.
$$
This version requires $|E|\le N$. For one specified edge take $j=\lfloor\log_q N\rfloor$. The statement has no hypothesis on the length of the shortest cycle.

In Lean the absolute bound means $\|Qa\|_2^2\le(2\sqrt q/(q+1))^2\|a\|_2^2$ for every real function of sum zero. Here $Q$ is ordinary simple random walk on vertices, distinct from the nonbacktracking chain. This is the norm formulation for the nonbipartite Ramanujan case. The [variational proof](Entropic/Variational.lean) passes from this hypothesis to a one-sided estimate and handles the constant component. The [spectral argument](Entropic/MeanZero.lean) now derives this norm estimate from adjacency eigenvalues.

The more general [**Entropic.threshold**](Entropic/Threshold.lean) assumes $\langle a,Qa\rangle\le (2\sqrt q/(q+1)+\delta)\|a\|_2^2$ and $\|Qa\|_2^2\le (1-\gamma)\|a\|_2^2$ on that same subspace. Given $0<\gamma\le1$, $B\ge0$ and $j\delta\le B$ with $\delta\ge0$, the upper window depends only on $q,\gamma,B,\varepsilon$. At all times [counting possible directed edges](Entropic/Lower.lean) gives $D_t\ge1-|E|q^t/(dN)$.

## From entropy to mixing

The [directed entropy estimate](Entropic/Drift.lean) bounds the deficit from $\log(dN)$ by $D+Cj\delta$ at every time $s\ge j$ in the stated radius range. The constants depend on $q$ alone. This estimate uses only the upper spectral condition. [Two steps](Entropic/TwoStep.lean) contract the squared norm of a mean-zero density difference supported on legal directed edges by a factor of at most $1-\gamma/8$. This part needs the absolute gap. Truncating before [iteration](Entropic/Iterate.lean) converts any deficit bound $D'$ at time $s$ to the [estimate](Entropic/Mix.lean)
$$
 D_{s+2a}\le\frac{D'+1}{M}+\frac{e^{M/2}}2\left(\sqrt{1-\gamma/8}\right)^a
$$
for $M>0$ and every nonnegative integer $a$. Uniformity in $s$ avoids a parity restriction on the upper window.

## Initial laws with unequal masses

Two estimates apply beyond uniform starting sets.

* [**Entropic.Regular.mix_law**](Entropic/Mix.lean) takes any probability law $p$ on the directed edges, with relative entropy at most $D'$ from uniform. Under the absolute gap condition, the estimate above holds after $2a$ steps with $s=0$ and this $p$. The application to time $s$ of the walk from a uniform set is a corollary.
* [**Entropic.Regular.capped_tv**](Entropic/Cap.lean) transfers an upper bound at time $t$ valid for every uniform start on $k$ edges to all initial laws with each atom at most $1/k$. The [extremal sum](Entropic/TopScore.lean) chooses the $k$ edges with the largest contributions to a test function. The set may depend on the test function.

The lower bound for uniform sets uses support size. A bound on the largest atom alone cannot imply it. In particular the uniform law on all edges satisfies every such cap with $1\le k\le dN$ and is stationary.

### How the initial masses govern the whole curve

[**Entropic.comparison**](Entropic/Comparison.lean) treats any law $p$ on the directed edges. Put $n=dN$ and $T(u)=\sum_{e:p(e)>u}p(e)$. For the two mean-zero bounds in the vertex scale above with $\delta\ge0$ and $0<\gamma\le1$, there is $B=B(q,\gamma)>0$ such that, for every $t\ge0$ integral and $0<\varepsilon\le1$,
$$
 T\left(\frac{q^t}{n\varepsilon}\right)-\varepsilon\le D_t\le
 T\left(\frac{q^{t-A}}n\right)+\varepsilon,\qquad
 A=B\frac{1+\delta\min\{t,\log_q n\}}{\varepsilon}.
$$
These are strict thresholds even when an atom has exactly the threshold mass.

For the [lower estimate](Entropic/LowerTail.lean), the descendants of the heavy atoms carry at least $T(u)$ and occupy at most $q^t/u$ states. For the [upper estimate](Entropic/UpperTail.lean), discard those atoms and normalize the rest if the retained mass exceeds $\varepsilon$. The formal proof reserves [an even number of steps](Entropic/Delay.lean) $2b$ for mixing and, when $t\ge 2b$, [chooses](Entropic/Selection.lean) $k=\lceil n/q^{t-2b}\rceil$. Either $k=1$ or the upper threshold satisfies $ku\le\varepsilon$. The capped estimate then applies. For [earlier times](Entropic/Early.lean) the retained mass is already small. Writing the strict tails as probabilities involving $\log_q(np(X))$ for $X$ of law $p$ is a separate change of notation.

## Endpoint entropy on vertices

[**Endpoint entropy, Entropic.constants**](Entropic/Bound.lean) fixes $q\ge2$ before choosing constants $C>0$ and $D\ge0$. These work simultaneously for all finite simple regular graphs of degree $d=q+1$, all $\delta\ge0$ satisfying the quadratic form hypothesis with $\rho=2\sqrt q/(q+1)+\delta$, and all vertex laws $\alpha$ with support at most $k\ge1$ and point masses at most $d/k$. For every integer $j\ge0$ with $kq^j\le N$,
$$
H(K_j)\ge\log k+j\log q-D-Cj\delta.
$$
This includes the point-mass start at $k=1$ and uniform laws on sets of size $k$. The theorem concerns the **endpoint**. The graph can have short cycles. The mixing result also needs a two-step contraction.

## The spectral hypothesis

The [quadratic form bound](Entropic/Gap.lean) in the Lean statement is
$$
\langle g,Qg\rangle\le \rho\langle g,g\rangle+
\frac{(\sum_xg(x))^2}{N}
$$
for every real $g$. The manuscript uses the second largest eigenvalue of ordinary random walk. The quadratic form bound holds for $\rho\ge0$ at least that eigenvalue, by subtracting the mean and applying the variational bound on the orthogonal complement of the constants. The entropy estimate needs no lower bound on the smallest eigenvalue.

The [explicit estimate](Entropic/Endpoint.lean) subtracts a constant [depending on the support parameters and degree](Entropic/Spectral.lean) from
$$
\log k+(A-\kappa\rho)\frac{2(q+1)}{q-1}j.
$$
If $A\le\kappa\rho$, the pointwise bound on the law suffices. Otherwise the spectral hypothesis gives a positive gap of at least $1-A/\kappa$. The [spectral estimate](Entropic/Spectral.lean) uses the square root of the occupation density. A [second use of the gap](Entropic/Gap.lean) applies directly to $V$ to estimate the contribution from $\alpha$. The [radius bound](Entropic/Radius.lean) and [bound on the initial law](Entropic/Flat.lean) make that estimate uniform over the source support.

## Directed starts and total variation

For a nonempty subset of legal directed edges, [the directed walk](Entropic/Head.lean) starts uniformly on that set. [The transfer](Entropic/EdgeSource.lean) compares its head distribution with a vertex start that chooses a fresh edge. The two laws need not be equal. The proof uses domination of one by twice the other and monotonicity of entropy on directed edges.

[Truncation](Entropic/Truncate.lean) turns an entropy deficit bound $D$ into a total variation bound $(D+1)/M+L\exp(M/2)/2$ for $M>0$, assuming the stated domination, mass preservation and quadratic contraction for subdensities with factor $L$. The [two-step argument](Entropic/TwoStep.lean) provides the contraction for this chain.

## The argument on the finite graph

For a probability law $\alpha$ on the vertices of a finite simple $d$-regular graph, write $K_i$ for the endpoint law after $i$ nonbacktracking steps. The first edge is uniform. Each later step chooses uniformly among the $q=d-1$ edges that do not reverse the preceding step. The [edge recursion](Entropic/Regular.lean) proves that $K_0=\alpha$, $K_1=Q\alpha$ and
$$
(q+1) QK_{i+1}=K_i+qK_{i+2},
$$
where $Q$ is ordinary random walk. The [support and pointwise bounds](Entropic/RegularBounds.lean) are separate. In particular the number of possible endpoints uses the number of paths and does not assume a tree neighborhood.

For $D_0=2K_0$, put $qD_{i+1}=2(q+1)K_{i+1}+D_i$ and $V=\sum_{i<j}D_i$. The [finite recursion](Entropic/RadialFlow.lean) gives $(I-Q)V=2(\alpha-K_j)$. With $f=V+K_j$, the [occupation estimate](Entropic/RegularRadial.lean) gives
$$
\left|\sum_x f(x)-\frac{2(q+1)j}{q-1}\right|\le20,\qquad
\left(\sum_x\sqrt{f(x)}\right)^2\le10000 k q^j
$$
for $k\ge1$ and at most $k$ starting vertices.

The [edge inequality](Entropic/Edge.lean) allows zero probabilities. On a positive transition from $x$ to $y$, the balance equation implies $V(y)=0$ if $f(x)=0$. Thus the [sum over edges](Entropic/EdgeAverage.lean) treats all zero cases without taking limits. It bounds
$$
A\sum_x f(x)-\kappa\langle\sqrt f,Q\sqrt f\rangle
\le H(K_j)+\langle\alpha,\log f\rangle+8(A+1).
$$
The [supporting inequality](Entropic/Support.lean) sets $A-2\kappa\sqrt q/(q+1)=(q-1)\log q/(2(q+1))$. Multiplication by the main term in the mass estimate gives exactly $j\log q$.

## Reproduction

Use Python 3.10 or later, Git, Lean 4.36.0 and the matching `leanchecker`. From this directory run

~~~sh
lake exe cache get
python3 verify.py
~~~

The [manifest](lake-manifest.json) pins Mathlib. If a matching build already exists, set `RESEARCH_PACKAGES` to the absolute path of the Lake packages directory. The verifier rebuilds all local modules in an empty directory, checks every theorem constant for nonstandard axioms, emits [named reports](targets.json), then replays each module with Lean's kernel against its imports. It reuses the pinned Mathlib build. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. Use `PROOF_JOBS=2` to run two workers.
