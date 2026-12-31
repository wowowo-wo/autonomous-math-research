# Curves of midpoints at fixed basepoints

[Proposition 4.2](../../../preprints/045-lipschitz-dimension/midpoint-fibers.tex) · [Lean statement](Light/TwinConclusion.lean) · [Coordinate construction](coordinate-graphs.md) · [Verification](lean-check.log)

## Statement

Take any straight subdivision schedule in the coordinate construction. Let $U$ be a nonempty relatively open part of its completed space. Suppose $f:U\to Y$ is $A$-Lipschitz and satisfies [the chain bound](Light/RadialBase.lean) with constant $C>0$. At step size $s>0$, a finite chain in the preimage of a set of diameter at most $s$ has endpoints at distance at most $Cs$.

If $Y$ is proper and doubling, there is a dense set of $w$ in $U$ with the following property. At the **fixed** basepoint $f(w)$, an infinitesimal pointed tangent $(Z,o)$ of $Y$ contains a point $b\ne o$ and a curve

$$
 v:[0,1]\longrightarrow \{p\in Z: d(o,p)=d(p,b)=d(o,b)/2\}.
$$

The curve is $A$-Lipschitz and has the chain bound with the original constant $C$. Two values of $v$ have distance at least $1/C$. The curve need not be parametrized injectively for this conclusion.

In [dense_midpoint_curves](Light/TwinPointed.lean) the positive scales tending to zero are chosen for $w$ before taking a limit. Every proper pointed subsequential limit along those scales has such a curve. The proof uses only the availability, infinitely often at each precision, of basepoint-preserving maps **on one ball** of rescaled radius $A+1$ with arbitrarily small additive distortion. No density of the images is required there. The result makes no claim about an arbitrary sequence of scales.

[The final theorem](Light/TwinConclusion.lean) proves existence of a proper limit with this property. The formal hypothesis on $Y$ is just [doubling](Light/TwinDoubling.lean). For possibly incomplete $Y$ the assertion about convergence uses precisely the ball convention below. The original proper doubling case is included.

## Proof

**A local slope bound controls the whole row.** In any nonempty open patch choose a closed ball of positive radius contained in the patch. Start with a fine edge whose length fits inside the remaining radius at its first endpoint. This condition passes to all the replacement paths. In the ball let $K$ be the supremum of endpoint image distances divided by physical edge lengths over the retained mesh from that level onward. It is at most $A$. If all slopes at a level are at most $K-e$, the triangle inequality along the replacement paths gives the same bound at preceding levels. Thus for every $e>0$ all sufficiently fine levels contain an edge of slope greater than $K-e$.

Choose such an edge at a tree stage, of length $0<r<e$, with $N$ leaves and $1/N\le e$. Write $a,b$ for the images of its endpoints. Every leaf belongs to a path of length $r$ at its midpoint. Its image is within $Kr/2$ of each endpoint image, whereas $d(a,b)>(K-e)r$. The base of this argument is [physical_edge](Light/TwinPhysical.lean). Its normalization cancels the change of parameter produced by restarting the mesh.

The [exact distance](Light/TwinRigid.lean) between leaves $i$ and $j$ is $r|i-j|/N$. Rounding down and clipping the index at $N-1$ gives [samples](Light/TwinRow.lean) $q:[0,1]\to U$ with

$$
 \left|r^{-1}d(q(s),q(t))-|s-t|\right|\le 2e.
$$

[The entire family](Light/TwinSamples.lean) satisfies the same midpoint bounds. The samples need no continuity.

**Fixing a center.** For $e_n=1/(n+1)$ let $W_n$ consist of those $w$ for which the preceding bounds hold with precision $e_n$ and $d(f(w),a)<e_nr$. For any particular witnesses the last inequality describes an open set. Their union meets every nonempty open patch, since the first endpoint in the construction is itself eligible. By [Baire's theorem](Light/TwinDense.lean) the intersection is dense. Choose $w$ in this intersection. [This fixes all the samples and scales](Light/TwinPatches.lean) with the discrepancy between $a$ and $f(w)$ tending to zero in the rescaled metric. The values of $K$ may vary.

**Passing to a proper limit.** Suppose that, for each $n$, a proper model $(Z,o)$ approximates the rescaled balls with error less than $e_n$ for arbitrarily large indices. The same model is used for all $n$. For each $n$ one can use any qualifying index at least $n$. The sample errors then only decrease. [The approximation](Light/TwinApprox.lean) sends $f(w)$ to $o$. It puts the opposite endpoint at a point $b_n$ within $A+2$ of $o$ and each sample at a point $v_n(t)$ within $d(o,b_n)/2+4e_n$ of both $o$ and $b_n$. [Compactness](Light/TwinCurveLimit.lean) gives simultaneous limits $b,v(t)$ along one ultrafilter. The triangle inequality forces both midpoint equalities.

Pairwise distances of samples converge to the distances on the interval, and pairwise rescaled image distances converge to the distances of the corresponding values of $v$. The first limit and the bound on $f$ give the Lipschitz estimate. For any finite chain of step $s$ whose image under $v$ has diameter at most $s$, all the required inequalities hold simultaneously along the filter with rescaled bound $s+\delta$ for every $\delta>0$. [Apply the original chain estimate](Light/TwinCurveLight.lean) and let $\delta$ decrease to zero. The maximum distance between values of $v$ is attained by compactness. Chaining from 0 to 1 in sufficiently short steps gives [the lower bound](Light/TwinSpan.lean) $1/C$ on this maximum. In particular $b\ne o$.

**Existence.** [ConvergesAt](Light/TwinBlowup.lean) requires, for every $R,e>0$, eventual basepoint-preserving maps on the rescaled closed ball of radius $R+e$ with additive error less than $e$, whose images come within $e$ of every point in the limit closed ball of radius $R$. It allows a margin at the boundary.

For an ultrafilter extending the tails of the selected indices, [complete the pseudometric space](Light/TwinRealization.lean) of sequences that stay at bounded rescaled distance from the center, using ultralimits of rescaled distances. Given $R,e$, doubling gives uniformly finite nets at relative precision $e/8$ in the balls of radius $R+e$. The labeled centers define points of the completion. They [approximate the limit ball](Light/TwinProper.lean) of radius $R$, so the completion is proper. The finitely many pair distances, including distances to the basepoint, are simultaneously accurate along the ultrafilter. [Nearest-label choices](Light/TwinCorrespond.lean) fixing the origin give the required maps. Extract strictly increasing indices with radii $n+1$ and errors $1/(n+1)$ and restrict to each fixed ball. This gives a genuine subsequence and a proper target for the curve.

## How many image centers are necessary?

**Paper argument, outside the Lean statement.** Every nonempty relatively open patch $V$ of $U$ has a Cantor set in $f(V)$ consisting entirely of image centers with the stated tangent property. The scales and tangents may depend on the center. This uses the particular dense intersection of open sets in the proof. Density alone would not suffice.

Indeed, $f$ is nonconstant on every nonempty open patch. A small ball in the patch contains a nondegenerate geodesic segment, since the ambient space is geodesic and has at least two points. If the segment had constant image, arbitrarily fine chains along it would contradict the lightness bound between its endpoints.

Start with an open ball whose closure in the compact domain lies in $V$. Given a parent open set at level $n$, its intersection with $W_n$ is nonempty and open. Choose two points of this intersection with distinct images. By continuity, choose nonempty open children of diameter at most $2^{-n-1}$ whose closures lie in that intersection and map into disjoint target balls. Each infinite binary sequence selects a unique point in the nested compact closures. This point belongs to every $W_n$. The shrinking diameters give continuity in the sequence, and the separation of sibling images gives injectivity after composition with $f$. Compactness identifies the image with Cantor space.

Consequently a proper doubling target cannot receive a Lipschitz light map from $U$ if, outside a countable set of centers, every fixed-center tangent has totally disconnected midpoint sets for pairs with one endpoint at its basepoint. The continuous image of the interval furnished by the theorem is connected and contains two distinct points.

## Scope

Proposition 4.2 asks for a single image basepoint. The coordinate proof gives a dense set of domain points and anchors one end of the midpoint pair at the limit basepoint. The identification with the finite replacements in the paper is a [separate mathematical argument](coordinate-graphs.md). Neither the covering upper estimate nor the behavior of tangents of the **source** is assumed in the Lean proof. Both remain separate problems in the formalization of Theorem 1.2.
