# A sharp covering threshold and obstructions to Lipschitz light maps

[Manuscript](../../../preprints/045-lipschitz-dimension/paper.pdf) · [Source](../../../preprints/045-lipschitz-dimension/paper.tex) · [Kernel replay](lean-check.log) · [Declaration list](targets.json)

## Manuscript and declarations

| Passage | Lean endpoint | Scope |
| --- | --- | --- |
| [Theorem 1.1](../../../preprints/045-lipschitz-dimension/paper.tex#L70) | [radial_main](Light/RadialTheorem.lean), [radial_sharpness](Light/SharpExample.lean) | Full radial conclusion and exponential sharpness |
| [Theorem 1.2](../../../preprints/045-lipschitz-dimension/paper.tex#L101) | [compact_radial_endpoint](Light/EndpointMain.lean) | A separate example at the same growth rate for a particular distance map |
| [One-dimensional space](../../../preprints/045-lipschitz-dimension/one-dimensional.tex#L9) | [one_dimensional](Light/TwinMain.lean) | Existence with Hausdorff dimension one, all open subsets, lower covering bound |
| [Proposition 4.2](../../../preprints/045-lipschitz-dimension/midpoint-fibers.tex) | [midpoint_tangents](Light/TwinConclusion.lean) | Dense set of fixed centers in the domain, light curves in exact midpoint sets, existence of a proper tangent for doubling targets |
| [Midpoints in targets](../../../preprints/045-lipschitz-dimension/midpoint-fibers.tex) | [open_flat and open_surface](Light/TwinOpen.lean) | Direct exclusion for targets with Euclidean limits at moving centers |
| [Slits and marks](../../../preprints/045-lipschitz-dimension/euclidean-tangents.tex#L19) | [diamond](Light/SlitDiamond.lean), [fan_cuts and disk_of_drawings](Light/SlitFan.lean) | Single disk and simultaneous layouts. Later insertions require projection and path data |
| [Proposition 3.1](../../../preprints/045-lipschitz-dimension/paper.tex#L330) and its local use | [completion_open_obstruction](Light/MeshCompletion.lean) | Requires the metric replacement system and dense endpoints |
| [Energy argument](../../../preprints/045-lipschitz-dimension/euclidean-tangents.tex#L138) | [finite_flat_quadratic](Light/FiniteObstruction.lean) | Finite obstruction once the rounds exist |
| [Growing depths](../../../preprints/045-lipschitz-dimension/euclidean-tangents.tex#L202) | [disk_neighborhood](Light/TransportCuts.lean) | Transfer through changes of metric and target norm |
| [Area and density](../../../preprints/045-lipschitz-dimension/euclidean-tangents.tex#L292) | [disk_area](Light/DiskArea.lean), [moving_density](Light/Density.lean) | From the projection, partition, chart and small-error data |
| [Theorem 1.3](../../../preprints/045-lipschitz-dimension/paper.tex#L126) | [moving_euclidean_plane](Light/ChartPlane.lean) | Metric limit on the compact surface given the stage and smoothing data |
| [Theorem 1.3](../../../preprints/045-lipschitz-dimension/paper.tex#L126) | [measured_from_stages](Light/MeasuredDisks.lean) | Measured convergence on the compact surface from finite-stage metric and area data |

## Theorem 1.1

For every nontrivial geodesic space, [radial_main](Light/RadialTheorem.lean) assumes that the lower limit of the supremal open-ball covering ratio, normalized by $t\log t$, vanishes as $t$ tends to infinity. The covering ratio allows infinity. One constant then works for the distance map from every basepoint. The [least Euclidean target dimension](Light/RadialDimension.lean) for a Lipschitz light map is one. [Controls](Light/RadialBase.lean) bounds every pair of endpoints joined by a finite chain in a preimage.

The key [packing estimate](Light/RadialPacking.lean) takes a chain of step at most $r$ whose radial image has diameter at most $r$. If its endpoints are at distance at least $tr/2$ and $t\ge512$, every cover of the open $tr$-ball about its first point by $N$ closed $r$-balls satisfies $t\log t\le1440N$. The intervals used in [the construction](Light/RadialGrid.lean) occupy separate radial ranges.

For $\mathcal H^1(B(x,R))\le AR$, [radial_length_main](Light/RadialTheorem.lean) gives $\exp(3000A)$. Conversely, for every integer $m\ge0$, [radial_sharpness](Light/SharpExample.lean) constructs a nontrivial compact geodesic space with $A=2(m+1)$ and a basepoint whose distance map requires a constant at least $2^m-1$. One binary tree with a horizontal path through its leaves suffices. The [intrinsic distance](Light/SharpPaths.lean), [geodesics](Light/SharpGeo.lean), [length bound](Light/SharpLength.lean) and [leaf obstruction](Light/SharpLight.lean) are part of the construction.

## A single space at the threshold

[compact_radial_endpoint](Light/EndpointMain.lean) gives a nontrivial compact geodesic space $Y$ and a point $o$ such that $d(o,\cdot)$ is not Lipschitz light. For every real $t\ge 2$,
$$
\frac{1}{262144}\le
\sup_{x\in Y,\ R>0}\frac{N(B(x,R),R/t)}{t\log t}
\le 52224.
$$
[Uniform covers](Light/ProfileGraph.lean) of the finite trees with their horizontal paths pass to the [completion of a scaled ultralimit](Light/EndpointSeq.lean). The limit has [compactness and geodesics](Light/EndpointGeo.lean) and its [unit sphere contains an isometric copy of the unit interval](Light/EndpointBase.lean). This interval obstructs the chosen distance map. The packing estimate gives the lower bound for large $t$. This conclusion concerns a single distance map and makes no claim about other maps on this example.

## Proposition 3.1 and Theorem 1.2

[MeshSystem](Light/MeshReplace.lean) records edges and length-preserving replacements in the complete ambient space. The transverse midpoint chains and the mesh have arbitrarily small relative step and mesh size together. From these data [the proof](Light/MeshLimit.lean) selects paths through midpoints with a large image defect and extends them to a nonexpansive curve. The composite has [no derivative](Light/MidDerivative.lean) at any interior time. Thus [MeshSystem.obstruction](Light/Midpoints.lean) rules out Lipschitz light maps to targets satisfying the almost-everywhere differentiability characterization of the Radon–Nikodým property for Lipschitz curves. The measure-theoretic equivalence of characterizations is external.

### The obstruction is local

The mesh system can be given on a dense vertex space before taking its metric completion. The [completion theorem](Light/MeshCompletion.lean) assumes density of the edge endpoints and rules out the maps on every nonempty open subset of the completion. [Small edges](Light/MeshLocalTail.lean) follow from the replacement paths and the arbitrarily fine good rounds. In a closed ball contained in the open set, [restart](Light/MeshRestart.lean) takes such an edge of length $L$ as the initial edge. Dividing the mesh times by $L$ and multiplying both transverse parameters by $L$ leaves the transverse distances unchanged. Only that closed ball has to be complete. [The local result](Light/MeshOpen.lean) also applies inside any host containing the complete space isometrically.

### A one-dimensional space with no finite Lipschitz dimension

[Light.Twin.one_dimensional](Light/TwinMain.lean) constructs a **single compact geodesic space** $B$. Every nonempty open subset of $B$ has Hausdorff dimension one and admits no Lipschitz light map into any finite-dimensional Euclidean space. This applies to every Lipschitz map, including nonlinear maps. In fact the same exclusion holds for each Banach target satisfying the real-curve Radon–Nikodým condition. For every real $t\ge 2$,
$$
\sup_{x\in B, R>0}N(B(x,R),R/t)\ge t\log(t)/262144.
$$
There is no geometric hypothesis on the input to this theorem. The earlier radial endpoint example and the present example serve different purposes. The two-sided estimate proved for the former does not transfer to the latter.

[The binary tree recursion](Light/TwinPattern.lean) starts with a stem. The two opposing runs lead to translated copies of the previous tree with their stems removed. [At round $j$](Light/TwinEdges.lean), interpolate every old coordinate along the height of each edge. Use coordinate $j+1$ for horizontal displacement. Two reflected trees share their leaves, with two steps between successive leaves. Tree rounds alternate with straight subdivisions.

Distances are infima over [finite walks](Light/TwinWalk.lean) using edges from any generation. Each [coordinate is nonexpanding](Light/TwinBounds.lean) on every later edge. This [separates distinct points](Light/TwinMetric.lean) and rules out shortcuts for [individual edges and whole rows of leaves](Light/TwinRigid.lean). The image of leaf $i$ is at distance $2|i-j|d_{k+1}$ from leaf $j$ in a replacement at round $k$. [Traces through each leaf](Light/TwinRoutes.lean) and the [transverse chain](Light/TwinBridge.lean) furnish the data of [the mesh system](Light/TwinSystem.lean).

The [endpoints of one level](Light/NetTwin.lean) give a $4d_j$-net in the completion with at most $2|E_j|$ centers. [Refining](Light/TwinSteps.lean) a finite walk to an arbitrarily fine common mesh preserves its budget. [Compactness of the path space](Light/NetGeodesic.lean) gives [geodesics](Light/TwinGeo.lean). At the even levels the decrease of mesh offsets the accumulated [total edge length](Light/NetGrowth.lean) in the [Hausdorff cost at every exponent greater than one](Light/NetDimension.lean). A distance function on each nonempty open set has an interval in its range, giving the [reverse inequality](Light/TwinDimension.lean). [Rademacher's theorem and the obstruction](Light/TwinObstruction.lean) give infinite Lipschitz dimension. The single-scale radial estimate gives the covering lower bound.

The actual straight factor after tree round $k$ (counting from zero) is $2(M(k)+1)$. The example uses $M(k)+1=2^{(k+4)^4}$. The Hausdorff dimension proof allows any larger factors. [The schedule lemma](Light/TwinDimension.lean) allows an arbitrary additional lower bound on their logarithms. The specific quartic exponent by itself does not meet the faster sufficient growth condition for the upper estimate in [the manuscript](../../../preprints/045-lipschitz-dimension/one-dimensional.tex#L167).

### Targets with Euclidean limits at moving centers

The last clause of [one_dimensional](Light/TwinMain.lean) also rules out Lipschitz light maps from any such open subset to any metric target whose blowups about arbitrary moving centers converge to the Euclidean plane. [open_surface](Light/TwinOpen.lean) applies this to the finite-stage chart hypotheses of Theorem 1.3.

Here is the shorter argument made possible by moving the centers. Let $K$ be the supremum of the image endpoint distance divided by mesh length over all edges, working inside a restarted mesh. An upper bound on slopes at any one level [propagates back](Light/TwinSlope.lean) to every earlier level. Thus all sufficiently late good levels contain an edge of slope greater than $K-\delta$. Each image midpoint lies within $Kr/2$ of both endpoint images for an edge of length $r$. Lightness [forces two of these images](Light/TwinLens.lean) to be separated by at least $cr$ for a fixed $c>0$. After rescaling, the [quadratic midpoint inequality](Light/TwinCollapse.lean) contradicts this separation when both the slope deficit and the approximation error are sufficiently small. [The argument](Light/TwinTarget.lean) uses no differentiability of the target. The fixed-center conclusion uses the following additional argument.

### Proposition 4.2 at a dense set of points

[The fixed-center proof](pointed-midpoints.md) works for every straight subdivision schedule of the coordinate model. For a Lipschitz light map from a nonempty open part into a doubling target, [midpoint_tangents](Light/TwinConclusion.lean) gives a dense set of domain points $w$ at which a tangent at the fixed image center $f(w)$ has a light curve in a midpoint set. One endpoint of the pair is the limit basepoint. The curve retains both constants and two of its values are at distance at least $1/C$.

[Ordered rows](Light/TwinSamples.lean) and [Baire category](Light/TwinPatches.lean) select a sequence of scales before testing any limit. The conclusion holds for all proper subsequential limits along that sequence. [Doubling compactness](Light/TwinBlowup.lean) supplies such a limit by pointed ball approximations with a boundary margin. The original target need not be complete under this convention. An independent argument with [two separated midpoints](Light/TwinTangent.lean) excludes fixed-center subsequential limits in a common normed model with the quadratic midpoint inequality, without requiring properness of that model.

[The comparison note](coordinate-graphs.md) explains how the coordinate system encodes the two trees and how finite distances are preserved. The full identification is a paper argument. The [finite regression check](../../../computational/045-lipschitz-dimension/check_fans.py) is separate from the proofs.

## Energy argument in Theorem 1.3

[Layer](Light/Layer.lean) allows subdivisions with gaps and a choice of marked point at every slit. The transverse separation is at least $\delta L$ and the step is at most $\delta L/(2C)$ for a slit of length $L$. For lightness constant $C$, [one of the marks](Light/Fan.lean) forces an increase in the energy on the two halves. [Refined.power_bound](Light/Refinement.lean) sums these gains with multiplicity along a choice of marks.

If every round cuts at least a fraction $1-1/(2k)$ of each active segment, [flat_energy](Light/FlatEnergy.lean) excludes a $1$-Lipschitz map with control $C$ whenever $k\kappa(\delta/(2C))^p>2$ under the stated midpoint inequality. For the [CN inequality](Light/Target.lean) this becomes $k>8C^2/\delta^2$. [neighborhood_obstruction](Light/LocalFailure.lean) allows arbitrary finite Lipschitz constants when every ball about the exceptional point has the specified deep cuts.

[Finite witnesses](Light/FiniteObstruction.lean) can be selected before choosing a target space. Even if a slit was described by an infinite set of possible marks, its transverse chain uses [finitely many](Light/FiniteChain.lean) of them. Recursively keeping the data at these marks produces a [finite subset](Light/FiniteRounds.lean) retaining all the rounds, including on every larger subspace. The same set rules out maps for every exponent and modulus satisfying the energy inequality.

For arbitrarily large $N$, suppose an ambient ball contains the data for rounds with control $N$, transverse ratio $c\rho$ and depth $k\ge (N/\rho)^N$, where $0<\rho\le1$. These assumptions allow a different $\rho$ at every step. [DiskRounds.deep](Light/ScaleCuts.lean) proves that this suffices for every fixed power and lightness constant. If such rounds occur in every ball about a point, [disk_neighborhood](Light/TransportCuts.lean) applies after changing the source metric by a bi-Lipschitz map and after changing the target norm by an equivalent one. The changed target has to satisfy the power inequality.

### The geometry of a cut

The exact diamond in [SlitNorm](Light/SlitNorm.lean) carries the norm used for the insertions. [SlitDiamond](Light/SlitDiamond.lean) proves segment interpolation and realizes one complete round with terminal distance equal to its prescribed length. [SlitLegs](Light/SlitLegs.lean) proves the bank and leg length formulas, strict interior containment away from the tips and disjointness of distinct open legs. [SlitFan](Light/SlitFan.lean) selects disjoint cuts of arbitrarily small mesh, avoiding finitely many forbidden parameters on each leg and retaining exactly the required fraction. Cuts on different legs have clearance greater than twice the mesh in the coordinate sup metric. The compactness proof in [SlitFamily](Light/SlitFamily.lean) works for any finite family of continuously parametrized arcs with disjoint interiors.

For a disk glued into a larger space, [SlitWalk](Light/SlitWalk.lean) assumes the interior has no identifications and that distances are approximated by broken paths through the diamond and exterior. Every path from the lowest mark of cost strictly below $\rho L/10$ is confined to the interior, even with arbitrary shortcuts between boundary points. This proves the lower bound for the extreme marks. [SlitCollapse](Light/SlitCollapse.lean) proves contraction of the collapse given the exterior cost bound and the projection to an arclength segment. With $n+1$ marks, [SlitLayer](Light/SlitLayer.lean) needs only $n\ge 5C$. [SlitAssembly](Light/SlitAssembly.lean) derives the required rounds from geometrically recorded insertions, saved transverse paths, gaps and projections to the earlier stages. The actual simultaneous gluing on a sphere, the required projections and lifts for that family, and the construction of the infinite sequence of modified disks remain external.

## Moving centers and area in Theorem 1.3

[The metric limit](Light/ChartPlane.lean) uses the [pointed ball approximation criterion](Light/ChartRescale.lean). For every moving center and every sequence of positive radii tending to zero, the maps center the balls exactly, control the error of all pairwise rescaled distances and approximate the whole closed target ball, including its boundary. The target is the Euclidean plane.

* The inputs in [Stages](Light/ChartMoving.lean) are the stage charts, their margins, multiplicative bounds on consecutive metrics and additive tail bounds on the final metric. The proof [selects the scales](Light/ChartSelect.lean) and obtains the [ball inclusions and additive error](Light/ChartComparison.lean) $(AK-1)(2R+u)+u$ for chart bound $A$, comparison factor $K$ and tail loss $u$.
* [Changing the metric](Light/ChartSmooth.lean) uses a homeomorphism with ambient distortion tending to one near the exceptional point. [Regular charts](Light/ChartRegular.lean) away from the point and [compactness](Light/ChartCompact.lean) remove the assumption that the centers converge to that point.
* [Area comparison](Light/CollapseArea.lean) assumes a surjective nonexpanding collapse with additive loss $u$. Outside the exceptional set, it uses countably many isometric pieces with disjoint measurable images. [Two chart comparisons](Light/ChartArea.lean) and [the collapse estimate](Light/DiskArea.lean) give bounds of $m(R-u)^2/Q^4$ and $mR^2 Q^4+a$ for the Hausdorff area of a ball of radius $R$. Here $m$ is the model unit ball area for the chosen normalization, $Q$ the chart bound and $a$ the exceptional area budget. [The density limit](Light/Density.lean) uses these bounds as $u/R$ and $a/(mR^2)$ tend to zero and $Q$ tends to one.

### Measured convergence for moving centers

[measured_from_stages](Light/MeasuredDisks.lean) uses the metric stages, [asymptotic comparison](Light/ChartSmooth.lean), regular charts away from the distinguished point, and the finite-stage area data in `AreaStages`. Near that point the input on the original metric consists of nonexpanding collapses with small additive errors, countably many isometric pieces with disjoint measurable images, small exceptional area, and charts with shrinking distortion and enough margin at the projected centers. [The density bounds](Light/MeasuredArea.lean) pass [through smoothing](Light/MeasuredSmooth.lean) and [to arbitrary centers](Light/MeasuredPlane.lean). [The normalization](Light/MeasuredSurface.lean) is exactly inverse squared radius times Mathlib's Euclidean Hausdorff measure `μHE[2]`.

For every sequence of centers and positive scales tending to zero, there is [one sequence of Borel approximations](Light/MeasuredMaps.lean) on expanding balls. The pushforwards of the restricted rescaled measures converge to Lebesgue measure against every continuous compactly supported real test function. The proof uses [ball comparison](Light/MeasuredMass.lean), [rescaling](Light/MeasuredZoom.lean), [Besicovitch covering](Light/MeasuredVitali.lean) and [localized weak convergence](Light/MeasuredPort.lean). The construction of the surfaces and verification of all finite-stage geometric hypotheses remain outside this result. It concerns the compact surface, with no assertion about removing a point.

## Scope

Theorems 1.2 and 1.3 remain partial.

* For Theorem 1.2, the matching local upper bound on the coordinate example, its Assouad and Nagata dimensions, light maps on all its weak tangents, the surface fillings, and their tangent bounds are outside the Lean proof.
* For Theorem 1.3, the metric and measured conclusions depend on geometric inputs. Constructing the iterated and infinite gluings, establishing the chart, area and smoothing hypotheses on the actual surfaces, uniformization, puncturing and the embeddings into the sequence space remain outside the proof. The CN characterization of CAT(0) targets and the renorming theorem for superreflexive spaces are external.

## Reproduction

Use Lean 4.36.0 and the Mathlib revision recorded in the Lake manifest. With the dependencies built under `.lake/packages`, run `python3 verify.py` from this directory. Alternatively set `RESEARCH_PACKAGES` to the absolute path of an existing package directory at the pinned revisions. The script builds from source in a fresh directory, inspects all local theorem dependencies, prints the named axiom reports and replays the modules with leanchecker. It allows propext, Classical.choice and Quot.sound. Run `python3 ../../../computational/045-lipschitz-dimension/check_fans.py` for the separate integer checks. The proof check does not establish novelty or constitute human peer review.
