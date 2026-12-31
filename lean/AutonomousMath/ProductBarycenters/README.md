# Prescribing Contracting Barycenters on Metric Sums

[Paper](../../../preprints/040-product-barycenters/paper.pdf) · [Finite checks](../../../computational/040-product-barycenters/) · [Verification log](lean-check.log)

## Conventions

* [`Split.Space`](ProductBarycenters/Base.lean) uses a real-valued pseudometric. Separation is explicit. The product distance is the **sum** of the factor distances.
* [`Split.Law`](ProductBarycenters/Laws.lean) is an integration functional represented by finitely many points with nonnegative real weights of sum one. Equality tests all real functions. Repeating a point or adding a zero weight does not change the functional.
* The extension property in [`Split.Injective`](ProductBarycenters/Base.lean) uses a partially prescribed relation on a pseudometric space. [`Split.hyper_injective`](ProductBarycenters/Hyper.lean) and [`Split.injective_hyper`](ProductBarycenters/Hyper.lean) connect this convention with the closed-ball intersection property for separated metrics. The argument does not assume the sum product is injective.
* [`Split.W`](ProductBarycenters/Dual.lean) is the dual formula for the 1-Wasserstein distance, the supremum of the difference of the integrals over real-valued 1-Lipschitz functions. The development uses this formula as the definition. [`Split.W_atom`](ProductBarycenters/Dual.lean) identifies distance to a point mass with mean distance to its support point.
* [`Split.Bar`](ProductBarycenters/Projection.lean) is a 1-Lipschitz map for this distance sending the mass at $x$ to $x$. [`Split.Splits`](ProductBarycenters/Projection.lean) requires two fixed contracting barycenter maps on the factors. They must give the coordinates of the product barycenter for every joint law, acting on its respective marginals.

## Main results

* [`Split.prescribe`](ProductBarycenters/Prescribe.lean) and [`Split.prescribe_coupled`](ProductBarycenters/Classification.lean) characterize the possible values at one arbitrary finite law in a sum product of injective metric spaces. They use the dual and coupling formulations respectively.
* [`Split.rigid_iff`](ProductBarycenters/Classification.lean) characterizes splitting of every contracting barycenter in the dual formulation when both factors are injective and each contains two distinct points. It holds exactly when each factor satisfies the point-mass test below.
* [`Split.coupled_iff`](ProductBarycenters/Joint.lean) gives the same classification directly with couplings. [`Split.hyper_product`](ProductBarycenters/Joint.lean) packages prescription and splitting for nontrivial hyperconvex factors. [`Split.tight_coupledRigid`](ProductBarycenters/CoupledRigidity.lean) proves sufficiency of the two tests for arbitrary nonempty metric factors.

## Finite sums

[`Split.Block`](ProductBarycenters/Blocks.lean) starts with a nontrivial hyperconvex metric space and closes under binary sum products. This represents any nonempty finite list of such factors, with any bracketing and different factor types. [`Split.Block.prescribe`](ProductBarycenters/Blocks.lean) proves single-law prescription in the coupling formulation on such a product.

One cannot simply use the two-factor theorem on a partial product, since the proof of that theorem assumes both inputs are injective. [`Split.Relay`](ProductBarycenters/Relay.lean) instead includes two nonnegative real parameters $a,b$ in the prescription. For a finite law $\mu$ and proposed value $x$, suppose
$$
d(x,z)+b\le\mathbb E_{U\sim\mu} d(U,z)+a\qquad\text{for every }z .
$$
We ask for a short map on laws with an extra real coordinate, taking $(\mu,a)$ to $(x,b)$ and $(\delta_z,0)$ to $(z,0)$. Both input and output use the sum distance. [`Split.relay_of_injective`](ProductBarycenters/Relay.lean) establishes this property for an injective factor. [`Split.Relay.add`](ProductBarycenters/Sum.lean) establishes it for the sum whenever it holds on both factors. The case $a=b=0$ recovers the prescription problem.

[`Split.sum_main`](ProductBarycenters/SumMain.lean) considers a product of two nonempty finite sums of nontrivial hyperconvex factors. It proves prescription, then identifies splitting across that grouping with the point-mass test on the whole product. [`Split.tight_add`](ProductBarycenters/TightSum.lean) identifies the test on the product with the conjunction of the tests on each side. Thus one may recurse down the chosen bracketing. The Lean statements are phrased for binary groupings, with a separate theorem for prescription on one block.

## The prescription problem

For one fixed law $\mu$ on the product, prescribe a point $z$ as its barycenter. An immediate necessary condition comes from comparing $\mu$ with each point mass. In the product metric $D$ it reads
$$
D(z,p)\le\mathbb E_{Z\sim\mu} D(Z,p)\qquad\text{for every }p.
$$

The extension problem has two levels. The prescribed law and point can be chosen arbitrarily subject to the inequalities. For each such choice, the map that realizes the value must act on **all** finite laws. This is one prescription at a time. Two different prescriptions can require different maps.

[`Split.transfer`](ProductBarycenters/Transfer.lean) allows one coordinate of the proposed value to exceed its marginal bounds by up to $r$ if the other coordinate has uniform margin at least $r$. [`Split.collapse`](ProductBarycenters/Collapse.lean) uses a modified pseudometric on the second space of laws. The resulting map and a real parameter together satisfy a sum-distance bound. [`Split.receive`](ProductBarycenters/Transfer.lean) takes this parameter as another input in the first coordinate. This retains the Lipschitz constant one by [`Split.W_joint`](ProductBarycenters/Projection.lean).

[`Split.prescribe`](ProductBarycenters/Prescribe.lean) proves the equivalence for two injective factors. The product itself need not be assumed injective. The construction makes no independence assumption on the coordinates of the law. The distance is additive, so the only distributional data in the point-mass tests are the two marginals.

## The splitting question

[`Split.Tight`](ProductBarycenters/Projection.lean) says that for a finite probability law $\mu$, a point $b$ and a real number $r$,
$$
\big(\forall x,\quad d(b,x)+r\le \mathbb{E}_{Z\sim\mu}d(Z,x)\big)
\quad\Longrightarrow\quad r\le 0 .
$$
This condition excludes a **uniformly** positive margin. It does not require that a test point give exact equality. The name is local to this formalization.

* [`Split.tight_rigid`](ProductBarycenters/Rigidity.lean) proves that if both nonempty metric spaces satisfy this condition, every contracting barycenter on their sum product splits. This implication does not need injectivity or an assumption that a barycenter exists.
* [`Split.tight_two`](ProductBarycenters/Examples.lean) excludes a positive margin for laws supported on at most two points. [`Split.tight_real`](ProductBarycenters/Examples.lean) does this on the real line for all finite laws.
* [`Split.not_tight_three`](ProductBarycenters/Examples.lean) tests three points $x,y,z$ at distance $r>0$ from $b$. It assumes that for each $w$ at least two of the three distances from $x,y,z$ to $w$ equal $r+d(b,w)$. The equal-weight law then gives margin $r/3$. The theorem states the distance condition explicitly.

## Why two prescriptions can conflict

[`Split.first_two_eq`](ProductBarycenters/Two.lean) compares two finite laws with the same first marginal. Assume the common first marginal and each second marginal are supported on at most two points. Then the first coordinates returned by **any one** contracting barycenter must agree. The joint laws need not themselves have two-point support. The proof uses explicit couplings. Neither factor has to be injective.

The accompanying examples distinguish the distance tests for one prescribed value from compatibility of several prescriptions. The Lean theorem gives the obstruction. Checking the specific rectangle and tripod, and deriving the transport cost from the two possible matchings, are separate arguments.

## A test using only distances to pairs

For a finite law $\mu$ on a hyperconvex space and real $r$, [`Split.gap`](ProductBarycenters/Gap.lean) gives the equivalence
$$
 \big(\exists b\ \forall x,\ d(b,x)+r\le\mathbb E d(Z,x)\big)
 \quad\Longleftrightarrow\quad
 \big(\forall x,y,\ d(x,y)+2r\le\mathbb E[d(Z,x)+d(Z,y)]\big).
$$
Here $Z$ has law $\mu$. Necessity uses the triangle inequality. For sufficiency, give the closed ball centered at $x$ radius $\mathbb E d(Z,x)-r$. The case $x=y$ guarantees a nonnegative radius. The remaining inequalities give the pairwise bounds for hyperconvexity.

Thus [`Split.gap_tight`](ProductBarycenters/Gap.lean) replaces the condition `Tight` by the following one. For every finite law and every $\varepsilon>0$, there are endpoints $x,y$ for which the expected excess $\mathbb E[d(Z,x)+d(Z,y)]-d(x,y)$ is less than $\varepsilon$. The endpoints may depend on the law and the tolerance.

## When does the factor test have a geometric interpretation?

For a nonempty hyperconvex factor [`Split.aligned_iff`](ProductBarycenters/Alignment.lean) removes probability measures from the test. Given any finite list of points and any $\varepsilon>0$, one pair of endpoints $x,y$ must satisfy
$$
  d(x,z)+d(z,y)< d(x,y)+\varepsilon
$$
for **every** point $z$ in the list. To pass from the expectation bound to a list of $n>0$ points, use its uniform law and tolerance $\varepsilon/n$. Each excess is nonnegative, so their sum bounds every one of them. The converse applies the inequality on the support.

[`Split.compact_endpoints`](ProductBarycenters/Compact.lean) proves that for a nonempty compact metric space the approximate finite test yields a single pair $x,y$ satisfying $d(x,z)+d(z,y)=d(x,y)$ for every point $z$ in the space. This last implication uses compactness of the space of endpoint pairs. It does not require hyperconvexity. A metric interval here contains all points satisfying the equality. There is no requirement that the geodesic between the endpoints be unique.

[`Split.geometric`](ProductBarycenters/GeometricMain.lean) states the splitting criterion for two nontrivial hyperconvex factors. Each factor must pass the approximate finite test. [`Split.compact_rigidity`](ProductBarycenters/GeometricMain.lean) gives the equivalent endpoint condition when both are compact. These two theorems use Mathlib's `MetricSpace` and the finite coupling formulation. The finite-sum result treats the two groups in a given decomposition. One can iterate `Split.tight_add` to test the individual factors. The deduction of a simultaneous coordinatewise decomposition for every factor is in the paper.

## Two formulations

[`Split.CouplingBar`](ProductBarycenters/Coupling.lean) requires the distance between outputs to be at most the mean cost for **every** finite coupling. [`Split.Bar.coupling`](ProductBarycenters/Coupling.lean) passes from a bound on the dual formula to this condition. [`Split.CouplingBar.doss`](ProductBarycenters/Coupling.lean) proves the necessary distance tests directly with a coupling to a point mass.

The separate lemma [`Split.CouplingBar.bar_of_duality`](ProductBarycenters/Coupling.lean) assumes the relevant duality bound. No equality between the cost infimum and the dual formula has been formalized here. The prescription theorem for the coupling condition does not take this duality bound as a hypothesis.

The [coupling proof of splitting](ProductBarycenters/CoupledRigidity.lean) compares the laws in question using explicit couplings. In the other direction, a positive uniform margin gives a nonsplitting map already in the dual formulation, hence also in the coupling formulation. Thus the classification in [Joint](ProductBarycenters/Joint.lean) also has no duality hypothesis.

These results concern finitely supported probability laws with arbitrary real weights. They do not formalize completion, Radon measures of infinite support, or a rule selecting the whole barycenter map measurably as the prescription varies.

## Reproduction

Use Python 3.10 or later, Git, Lean 4.36.0 and the matching `leanchecker`. From this directory run

~~~sh
lake exe cache get
python3 verify.py
~~~

The [manifest](lake-manifest.json) pins Mathlib. If a matching build already exists, set `RESEARCH_PACKAGES` to the absolute path of the Lake packages directory. The verifier rebuilds all local modules in an empty directory, checks every theorem constant for nonstandard axioms, emits [named reports](targets.json), then replays each module with Lean's kernel against its imports. It reuses the pinned Mathlib build. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. Use `PROOF_JOBS=2` to run two workers.
