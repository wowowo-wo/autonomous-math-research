# Research catalogue

The identifiers below refer to results. Each entry includes a manuscript, machine-checked theorems and separate computations. [Verification scope](AI_DISCLOSURE.md) · [Change history](history.md)


## 001 · Combinatorics

[Two Conjectures of Boyles on Square Lights Out: A Proof and a Counterexample in Lean 4](preprints/001-lights-out/)

For square Lights Out we construct a basis of two quiet patterns for every board of side 2·3ᵏ − 1 with positive integer k, proving Boyles’s Conjecture 5.1. We disprove Conjecture 5.2 at a = 57 and k = 2. The kernel is trivial for side 56 and nontrivial for side 3248. The counterexample relies on two native_decide computations and hence on Lean’s compiler and runtime. The exact nullity 36 for side 3248 is a separate Python calculation.

Version 0.1.0-rc1 · [10.5281/zenodo.25697964](https://doi.org/10.5281/zenodo.25697964)

All versions · [10.5281/zenodo.25697963](https://doi.org/10.5281/zenodo.25697963)

[PDF](preprints/001-lights-out/paper.pdf) · [Citation](preprints/001-lights-out/CITATION.cff) · [Proof](lean/AutonomousMath/LightsOut/) · [Tests](computational/001-lights-out/) · [Japanese notes](research_notes/001-lights-out/)


## 002 · Graph theory

[A Polynomial-Time Algorithm for the Cooling Number of Spider Graphs, Formalized in Lean 4](preprints/002-spider-cooling/)

We give an algorithm for computing the cooling number and deciding threshold queries for spider graphs with arbitrary positive arm lengths. The number of arms is part of the input. Lean proves correctness and polynomial bounds in the number of vertices under a specified cost model. A separate written argument relates the model to word RAM operations. The bound does not imply polynomial time in the bit length of compressed arm lengths.

Version 0.1.0-rc1 · [10.5281/zenodo.25698018](https://doi.org/10.5281/zenodo.25698018)

All versions · [10.5281/zenodo.25698017](https://doi.org/10.5281/zenodo.25698017)

[PDF](preprints/002-spider-cooling/paper.pdf) · [Citation](preprints/002-spider-cooling/CITATION.cff) · [Proof](lean/AutonomousMath/SpiderCooling/) · [Tests](computational/002-spider-cooling/) · [Japanese notes](research_notes/002-spider-cooling/)


## 003 · Probability and algorithms

[Testing Symmetric Markov Chains from One Trajectory with O(n/ε) Transitions](preprints/003-markov/)

For an arbitrary starting state, a single trajectory of $O(n/\varepsilon)$ transitions suffices to distinguish $P=Q$ from discrepancy greater than $\varepsilon$ with error at most $1/3$. The [formal target](lean/AutonomousMath/MarkovTest/Definitions/Def_TCS500_D_Analysis.lean) assumes symmetric chains on $n\ge 2$ states and rational $0<\varepsilon\le 1/4$. The program searches finite decision tables exhaustively. The bound counts observations and gives no polynomial running time guarantee.

Version 0.1.0 · [10.5281/zenodo.25698267](https://doi.org/10.5281/zenodo.25698267)

All versions · [10.5281/zenodo.25698266](https://doi.org/10.5281/zenodo.25698266)

[PDF](preprints/003-markov/paper.pdf) · [Citation](preprints/003-markov/CITATION.cff) · [Proof](lean/AutonomousMath/MarkovTest/) · [Tests](computational/003-markov/) · [Japanese notes](research_notes/003-markov/)

## 004 · Graph theory

[Local Neighborhoods Determine Planar Graphs up to Small Edit Distance](preprints/004-planar/)

For every $\varepsilon>0$ there exists a radius $r$ such that two simple planar graphs on $n\ge 1$ vertices with identical multisets of rooted radius-$r$ balls differ by at most $\varepsilon n$ edge edits after relabeling. The radius is independent of the maximum degree. The [formal target](lean/AutonomousMath/PlanarLocal/Definitions/Def_TCS500_D_Graphs.lean) requires exact agreement of the multisets.

Version 0.1.0 · [10.5281/zenodo.25698285](https://doi.org/10.5281/zenodo.25698285)

All versions · [10.5281/zenodo.25698284](https://doi.org/10.5281/zenodo.25698284)

[PDF](preprints/004-planar/paper.pdf) · [Citation](preprints/004-planar/CITATION.cff) · [Proof](lean/AutonomousMath/PlanarLocal/) · [Tests](computational/004-planar/) · [Japanese notes](research_notes/004-planar/)

## 005 · Discrete geometry

[A two-vertex quasigeodesic that misses part of the joining edge](preprints/005-tetrahedron/)

On a regular tetrahedron, a simple closed polygonal curve passes through exactly two vertices $A$ and $B$. The curve satisfies the two-sided angle inequalities in the formalization, yet misses $(0,3,3)$, a point one quarter of the way from $A=(0,0,0)$ to $B=(0,12,12)$. This refutes the formal assertion that the entire segment $AB$ lies on every such curve.

Version 0.1.0 · [10.5281/zenodo.25698290](https://doi.org/10.5281/zenodo.25698290)

All versions · [10.5281/zenodo.25698289](https://doi.org/10.5281/zenodo.25698289)

[PDF](preprints/005-tetrahedron/paper.pdf) · [Citation](preprints/005-tetrahedron/CITATION.cff) · [Proof](lean/AutonomousMath/Tetrahedron/) · [Tests](computational/005-tetrahedron/) · [Japanese notes](research_notes/005-tetrahedron/)

## 006 · Graph theory

[Patrol Capture on Grids and Chordal Graphs](preprints/006-patrol/)

A cop announces a walk and must catch a robber who knows the entire walk. On a rectangular grid, the minimum capture radius is half the shorter side rounded down. A finite certificate of affine inequalities proves the lower bound simultaneously for all sizes. On chordal graphs we disprove Conjecture 5.3 of Chiarelli, Dorbec, Stojaković and Taranenko. For every integer radius at least two, a clique with four attached paths attains that radius without either proposed weak retract.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/006-patrol/paper.pdf) · [Lean](lean/AutonomousMath/Patrol/) · [Checks](computational/006-patrol/) · [日本語](research_notes/006-patrol/) · [Citation](preprints/006-patrol/CITATION.cff)

## 007 · Graph theory

[Almost-Sure Capture on a Reversible Patrol](preprints/007-reversible-patrol/)

A cop sees no robber and must move along one publicly announced walk, but the cop can secretly reverse direction. We show that on any finite connected graph the least radius for almost-sure capture equals the winning radius of an unrestricted cop who sees the robber. In particular it is zero on every finite tree. A single walk permits a hidden choice among arbitrarily many prescribed pursuit paths after the same observable prefix.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/007-reversible-patrol/paper.pdf) · [Lean](lean/AutonomousMath/ReversiblePatrol/) · [Checks](computational/007-reversible-patrol/) · [日本語](research_notes/007-reversible-patrol/) · [Citation](preprints/007-reversible-patrol/CITATION.cff)

## 008 · Graph theory

[Sharp Cooling Bounds and Exact Spectra for Lexicographic Graph Products](preprints/008-cooling/)

Let n be the cooling number of a connected base graph with at least two vertices. For triangle-free bases the product has cooling number at most floor(4n/3) + 1. Trees realize every integer from n to this bound. For general connected bases the sharp upper bound is floor(3n/2), except at n = 3 where it is 5. We determine every intermediate value and give exact formulas for path and cycle bases with any nonempty second factor. Lean checks the formal statements in a graph model with specified shortest-path distances. No human has verified the results or their correspondence with the original questions.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/008-cooling/paper.pdf) · [Lean](lean/AutonomousMath/Cooling/) · [Checks](computational/008-cooling/) · [日本語](research_notes/008-cooling/) · [Citation](preprints/008-cooling/CITATION.cff)

## 009 · Combinatorics

[Total Acquisition on Hexagonal Parallelograms of Widths Five and Nine](preprints/009-hexagonal/)

We prove that the total acquisition number of the five-row hexagonal parallelogram of length n is ceil(n/6) for every n at least seven. We also prove that the nine-row board of length 32 needs ten stacks, disproving the proposed volume formula for all lengths at width nine. The new arguments concern lower bounds. The upper-bound certificates in Bases.lean are adapted from Hervé Hocquard, arXiv:2612.32412v3, CC BY 4.0. Both results are formalized in Lean 4.36.0. One width-five finite check uses native_decide.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/009-hexagonal/paper.pdf) · [Lean](lean/AutonomousMath/Hexagonal/) · [Checks](computational/009-hexagonal/) · [日本語](research_notes/009-hexagonal/) · [Citation](preprints/009-hexagonal/CITATION.cff)

## 010 · Cellular automata

[Full Sweeps of Elementary Cellular Automaton Rule 57](preprints/010-rule57/)

We characterize the Boolean maps realized by a sequence of full sweeps of rule 57 on a ring. In each sweep every site updates once, with arbitrary ties. On three sites exactly the permutations occur. For $n\ge4$, the strictly sequential sweeps generate the alternating group on configurations. With ties, a nonpermutation is attainable precisely when one can choose $2^{n-3}$ disjoint pairs of inputs with equal outputs within each pair. We give a synthesis procedure from a truth table.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/010-rule57/paper.pdf) · [Lean](lean/AutonomousMath/Rule57/) · [Checks](computational/010-rule57/) · [日本語](research_notes/010-rule57/) · [Citation](preprints/010-rule57/CITATION.cff)

## 011 · Discrete geometry

[The Largest Triangle Cut Out by Three Grid Lines](preprints/011-grid-triangles/)

Three lines, each through two points of an $n$ by $n$ unit grid, can enclose a triangle much larger than the grid itself. For $n\ge4$ we prove that the largest area is $((n-2)^2+1)^2$, as proposed by Giovanni Resta. We classify all maximizing triples up to the symmetries of the square. A bound in terms of three integer determinants reduces large grids to two cases. The small grids admit a finite verification using integer arithmetic.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/011-grid-triangles/paper.pdf) · [Lean](lean/AutonomousMath/GridTriangles/) · [Checks](computational/011-grid-triangles/) · [日本語](research_notes/011-grid-triangles/) · [Citation](preprints/011-grid-triangles/CITATION.cff)

## 012 · Dynamical systems

[Purity of Noncrossing Gliders in Stranded Cellular Automata](preprints/012-strands/)

Every noncrossing periodic diagram of finitely many strands with nonzero drift admits a turning rule generating the same diagram with the purity bit set to straight. This answers the existence question following Corollary 7.20 of Alexa Renner, arXiv:2601.21007. We treat both full-parent and incoming-only readings of the rule. For the full-parent reading a finite graph at each boundary leaves two possible rules. A parity argument excludes one, and the other forces a nonempty column to repeat indefinitely. Lean 4.36.0 verifies the theorem for ordered strand tracks, with native_decide used for finite computations.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/012-strands/paper.pdf) · [Lean](lean/AutonomousMath/Strands/) · [Checks](computational/012-strands/) · [日本語](research_notes/012-strands/) · [Citation](preprints/012-strands/CITATION.cff)

## 013 · Extremal combinatorics

[Fours and Sevens on the Infinite Minesweeper Grid](preprints/013-minesweeper/)

On the infinite Minesweeper grid the greatest possible number of fours per mine tends to 3/2, but no finite nonempty configuration attains this ratio. A local discharging certificate proves the strict inequality. For sevens we determine the maximum for every positive number of mines and the minimum number of mines needed for any prescribed target. The formula corrects entries 10 and 27 of OEIS A302931, revision 8. Lean checks both results. The proof for fours uses native_decide and additionally trusts the Lean compiler and runtime. No human has verified the results or the correspondence with the questions.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/013-minesweeper/paper.pdf) · [Lean](lean/AutonomousMath/Minesweeper/) · [Checks](computational/013-minesweeper/) · [日本語](research_notes/013-minesweeper/) · [Citation](preprints/013-minesweeper/CITATION.cff)

## 014 · Cellular automata

[Timed Crossover Gates for Nine Sandpile Neighborhoods](preprints/014-timed-gates/)

Concha-Vega and Perrot conjectured that ten subsets of the Moore neighborhood admit no timed crossover in the parallel sandpile model. Three explicit configurations give timed crossovers for nine of them, including the full Moore neighborhood. In both single-input experiments the designated output fires for the first time at the same delay, and both transverse sides stay silent through that delay. For the remaining neighborhood, code 35, each firing advances exactly one row per time step. This prevents equal delays in the two directions.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/014-timed-gates/paper.pdf) · [Lean](lean/AutonomousMath/TimedGates/) · [Checks](computational/014-timed-gates/) · [日本語](research_notes/014-timed-gates/) · [Citation](preprints/014-timed-gates/CITATION.cff)

## 015 · Extremal combinatorics

[How Many Different Clues Fit on a Super Minesweeper Board?](preprints/015-row-column-mines/)

On an $n$ by $n$ board, each empty cell displays the number of mines in its row and column together. For every $n\ge5$ the largest possible number of distinct clues is $2n-3$. The upper bound holds even if zero is absent. A triangular construction realizes every value from $0$ to $2n-4$ and proves a conjecture of Bubbler.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/015-row-column-mines/paper.pdf) · [Lean](lean/AutonomousMath/RowColumnMines/) · [Checks](computational/015-row-column-mines/) · [日本語](research_notes/015-row-column-mines/) · [Citation](preprints/015-row-column-mines/CITATION.cff)

## 016 · Graph algorithms and metric geometry

[Flow Sparsification by Finite Metric Transport](preprints/016-flow-transport/)

The graph preserves all simultaneously routable terminal demands up to a factor of $1+\varepsilon$. Its size depends only on the terminal count and the tolerance. Lean verifies the existence, quality and size assertions and the finite transport theorem. The deterministic running-time assertion is not formalized.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/016-flow-transport/paper.pdf) · [Lean](lean/AutonomousMath/FlowTransport/) · [Checks](computational/016-flow-transport/) · [日本語](research_notes/016-flow-transport/) · [Citation](preprints/016-flow-transport/CITATION.cff)

## 017 · Graph coloring and linear algebra

[Prescribing the Sizes of Optimal Multicolorings and Graph Representations](preprints/017-multicoloring/)

One graph realizes any prescribed nonzero additive submonoid of the nonnegative integers as the sizes attaining the optimum, with zero adjoined. For each integer rate $r\ge3$, multicoloring, orthogonal representations and fitting matrices over every field have the same minimum at each size. Lean verifies the common cost formula and examples with exponentially long periods or transients. The general size and geometry bounds and the treewidth upper bounds are proved in the paper.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/017-multicoloring/paper.pdf) · [Lean](lean/AutonomousMath/Multicoloring/) · [Checks](computational/017-multicoloring/) · [日本語](research_notes/017-multicoloring/) · [Citation](preprints/017-multicoloring/CITATION.cff)

## 018 · Graph representations and group theory

[Signed Word Equations and Attainment of Fractional Graph Ranks at Four](preprints/018-rank-four/)

A graph on 274 vertices with independence number four has minimum fitting rank $4d+1$ over every field of characteristic different from two at each positive block size $d$. Minimization over fields and real or complex orthogonal representations of the complement give the same value. Lean verifies this example and classifies common attaining sizes for the signed word construction. The effective undecidability reduction and its geometric restrictions are proved in the paper.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/018-rank-four/paper.pdf) · [Lean](lean/AutonomousMath/RankFour/) · [Checks](computational/018-rank-four/) · [日本語](research_notes/018-rank-four/) · [Citation](preprints/018-rank-four/CITATION.cff)

## 019 · Metric geometry and distributed algorithms

[Colored and Uncolored Dimension Growth on Graphs of Maximum Degree Three](preprints/019-dimension-growth/)

The paper separates two dimension growth functions on a connected graph of maximum degree three. Lean verifies the exact radius factor $\lceil N/2\rceil$ for converting covers into colorings in general metric spaces, the finite obstructions below it and the sharp density threshold for infinite palettes. The degree-three construction is proved in the paper.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/019-dimension-growth/paper.pdf) · [Lean](lean/AutonomousMath/DimensionGrowth/) · [Checks](computational/019-dimension-growth/) · [日本語](research_notes/019-dimension-growth/) · [Citation](preprints/019-dimension-growth/CITATION.cff)

## 020 · Metric geometry, persistence and linear index coding

[Rigidity and Universality for Approximation Costs of Component Persistence Modules](preprints/020-component-costs/)

The permitted distances determine whether the minimum number of relations is always linear in the number of copies, independently of the field. In the other case even three-distance ultrametrics realize arbitrary systems of matrix equations. Lean checks this dichotomy, attainment at a common rate and comparisons at prescribed sizes, including the ultrapower criterion. The characterization of comparisons in the limit by field characteristic has a written proof.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/020-component-costs/paper.pdf) · [Lean](lean/AutonomousMath/ComponentCosts/) · [Checks](computational/020-component-costs/) · [日本語](research_notes/020-component-costs/) · [Citation](preprints/020-component-costs/CITATION.cff)

## 021 · Ball intersections in graphs

[Equal Radii and the Helly Gap of a Graph](preprints/021-helly-gap/)

A unit enlargement for equal radii allows a Helly gap of order $\log n$ on at most $n$ vertices, even for bipartite subgraphs of the square grid. Requiring the unit bound also for all triples reduces the extremal order to $\log\log n$ on general graphs. Tests with one exceptional radius recover the gap within a factor of five.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/021-helly-gap/paper.pdf) · [Lean](lean/AutonomousMath/HellyGap/) · [Checks](computational/021-helly-gap/) · [日本語](research_notes/021-helly-gap/) · [Citation](preprints/021-helly-gap/CITATION.cff)

## 022 · Metric recovery from triple reports

[Sharp Recovery of Metrics from Triple Merge Times](preprints/022-triple-reports/)

Given the two shortest distances in each labeled triple, accurate within a factor $Q$, one estimator recovers the metric within the sharp factor $\sqrt{Q^6+Q^2}$ for all $Q\ge1$ and $n\ge5$. A truncation is exactly recoverable at $Q=1$. Its optimal error, modulus of continuity and sampling cost change at the same threshold.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/022-triple-reports/paper.pdf) · [Lean](lean/AutonomousMath/TripleReports/) · [Checks](computational/022-triple-reports/) · [日本語](research_notes/022-triple-reports/) · [Citation](preprints/022-triple-reports/CITATION.cff)

## 023 · Component search and weighted treedepth

[Derandomizing Component Search and Approximating Weighted Treedepth](preprints/023-component-search/)

One order costs at most 200 times the expected cost of any distribution on search orders, for every target simultaneously. This transfers weighted-average approximations to weighted treedepth. With a randomized separator algorithm the paper obtains an $O(\sqrt{\log(2n)})$ approximation with probability at least $2/3$.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/023-component-search/paper.pdf) · [Lean](lean/AutonomousMath/HubLabels/) · [Checks](computational/023-component-search/) · [日本語](research_notes/023-component-search/) · [Citation](preprints/023-component-search/CITATION.cff)

## 024 · The cost of imposing an order on hub labels

[The Cost of Hierarchy in Customizable Hub Labeling](preprints/024-customizable-hubs/)

Every all-path hub labeling of a finite graph admits a hierarchy with weighted total price at most 20,289 times the input cost. A single order can keep every row within a factor of 8,116,000. The construction answers the average-size question of Blum and Storandt.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/024-customizable-hubs/paper.pdf) · [Lean](lean/AutonomousMath/Hierarchy/) · [Checks](computational/024-customizable-hubs/) · [日本語](research_notes/024-customizable-hubs/) · [Citation](preprints/024-customizable-hubs/CITATION.cff)

## 025 · Planar fitting from all pairwise distances

[Fitting Planar Distances with Bounded Additive Error](preprints/025-planar-fitting/)

A deterministic polynomial-time algorithm fits a complete rational distance table in the Euclidean plane. Its maximum additive error is at most a constant times the best possible error. The proof controls the accumulated error of all consistent sign choices on every closed walk.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/025-planar-fitting/paper.pdf) · [Lean](lean/AutonomousMath/PlaneFit/) · [Checks](computational/025-planar-fitting/) · [日本語](research_notes/025-planar-fitting/) · [Citation](preprints/025-planar-fitting/CITATION.cff)

## 026 · Selecting merge times on samples of one size

[Which Merge Times Determine a Finite Metric up to Bounded Error?](preprints/026-merge-ranks/)

Observing selected merge times on every labeled sample of one fixed size permits bounded recovery exactly when the corresponding comparisons distinguish all partitions. A numerical criterion decides when this holds. The optimal factor is then the square root of two. This extends the exact triple case of 022 to arbitrary sample sizes and choices of entries.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/026-merge-ranks/paper.pdf) · [Lean](lean/AutonomousMath/MergeRanks/) · [Checks](computational/026-merge-ranks/) · [日本語](research_notes/026-merge-ranks/) · [Citation](preprints/026-merge-ranks/CITATION.cff)

## 027 · Single linkage on every interval

[Single Linkage on Every Interval of an Ordered Metric Space](preprints/027-interval-linkage/)

Single linkage on any one interval needs only a tree. A single graph serving every interval can require all pairs for exact recovery. The optimal worst-case size at fixed stretch above one is of order n log n log log n through stretch two, and n log n above two. The same transition holds for relations in interleaved linear presentations, with the square of the scale factor in place of the stretch.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/027-interval-linkage/paper.pdf) · [Lean](lean/AutonomousMath/IntervalLink/) · [Checks](computational/027-interval-linkage/) · [日本語](research_notes/027-interval-linkage/) · [Citation](preprints/027-interval-linkage/CITATION.cff)

## 028 · Asymptotic dimension and colorings of shift graphs

[Asymptotic Dimension and Colorings of Shift Graphs](preprints/028-shift-graphs/)

A family of shift graphs with growing window lengths has asymptotic dimension at most one or infinite. The criterion uses ordinary colorings of the graphs of exact-length walks on the alphabet. For one scale, the iterated logarithm of the required palette is determined up to an additive constant independent of the alphabet and the window length.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/028-shift-graphs/paper.pdf) · [Lean](lean/AutonomousMath/ShiftGraphs/) · [Checks](computational/028-shift-graphs/) · [日本語](research_notes/028-shift-graphs/) · [Citation](preprints/028-shift-graphs/CITATION.cff)

## 029 · Adaptive reconstruction of finite metrics

[Adaptive Reconstruction of Finite Metrics](preprints/029-adaptive-reconstruction/)

One randomized procedure recovers every metric on n labels and certifies the result. The expected number of queries is bounded in terms of the smallest realizing graph, allowing hidden vertices, and the fewest entries determining the input. The same order is necessary under prescribed budgets, even for approximation to within less than one twelfth of the diameter.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/029-adaptive-reconstruction/paper.pdf) · [Lean](lean/AutonomousMath/Recover/) · [Checks](computational/029-adaptive-reconstruction/) · [日本語](research_notes/029-adaptive-reconstruction/) · [Citation](preprints/029-adaptive-reconstruction/CITATION.cff)

## 030 · Average hyperbolicity

[A Sharp Square Root Bound for Average Hyperbolicity](preprints/030-average-hyperbolicity/)

A bounded symmetric similarity with mean three-point defect H admits a hierarchical approximation with mean error at most 198√(bH), where b bounds the entries. This gives the exponent asked for by Yim. The estimates also control the number of clusters and apply to ultrametric and tree approximation of finite distances.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/030-average-hyperbolicity/paper.pdf) · [Lean](lean/AutonomousMath/MeanTree/) · [Checks](computational/030-average-hyperbolicity/) · [日本語](research_notes/030-average-hyperbolicity/) · [Citation](preprints/030-average-hyperbolicity/CITATION.cff)

## 031 · Steiner forest costs

[Estimating Steiner Forest Costs from Minimum Spanning Trees](preprints/031-steiner-forests/)

Given the length of every demand and a minimum spanning tree on the endpoints of demands at least as long as each threshold, the greatest ratio of compatible optimal costs is of order log n / log log n. Even a perfect matching with a unique tree at each level can realize this uncertainty. The upper bound gives a nearly linear randomized estimator in the distance query model.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/031-steiner-forests/paper.pdf) · [Lean](lean/AutonomousMath/LevelTrees/) · [Checks](computational/031-steiner-forests/) · [日本語](research_notes/031-steiner-forests/) · [Citation](preprints/031-steiner-forests/CITATION.cff)

## 032 · Stability of metric completions

[Stability of Metric Completions from Interval Data](preprints/032-metric-completions/)

The Hausdorff distance between two families of metric completions equals the largest change in a coordinatewise infimum or supremum. On a finite graph the sharp amplification factor is the length of a longest induced path for exact data and of a longest simple path for intervals. A minimax estimate can satisfy every observation without increasing its error.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/032-metric-completions/paper.pdf) · [Lean](lean/AutonomousMath/CompletionSets/) · [Checks](computational/032-metric-completions/) · [日本語](research_notes/032-metric-completions/) · [Citation](preprints/032-metric-completions/CITATION.cff)

## 033 · Tropical rank of entrywise sums

[Tropical Rank of Entrywise Sums and Injective Hulls of Metric Products](preprints/033-tropical-rank/)

The tropical rank of an ordinary entrywise sum is bounded in terms of the two ranks. Exponential growth is necessary, even for the sum of a two-valued matrix and its transpose. For unbounded metric spaces, the injective hull of a sum product has finite asymptotic rank precisely when both products with a line have hulls of finite asymptotic rank.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/033-tropical-rank/paper.pdf) · [Lean](lean/AutonomousMath/SumRank/) · [Checks](computational/033-tropical-rank/) · [日本語](research_notes/033-tropical-rank/) · [Citation](preprints/033-tropical-rank/CITATION.cff)

## 034 · Equivariant quasiflats

[Equivariant Quasiflats in Spaces with Barycenters](preprints/034-equivariant-quasiflats/)

For uniformly proper actions with equivariant barycenters, every free abelian subgroup of rank n preserves a quasiflat with constants depending only on n. The sharp universal infimum in the symmetric inequalities is the fourth root of n. Finite averaging gives arbitrarily fine almost isometric grids in the stable norm.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/034-equivariant-quasiflats/paper.pdf) · [Lean](lean/AutonomousMath/Quasiflats/) · [Checks](computational/034-equivariant-quasiflats/) · [日本語](research_notes/034-equivariant-quasiflats/) · [Citation](preprints/034-equivariant-quasiflats/CITATION.cff)

## 035 · Uniform bounds for clone-robust weights

[Uniform Lipschitz Bounds for Clone-Robust Weights in Metric Spaces](preprints/035-clone-weights/)

A single-linkage rule gives positive weights with Lipschitz bounds independent of both the sample size and the number of near duplicates. The sharp locality coefficients for this rule are 1 for one insertion, 2 for one center and 3 for any number of centers. Approximating all weights takes quadratically many distance queries even on ultrametrics.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/035-clone-weights/paper.pdf) · [Lean](lean/AutonomousMath/RobustWeights/) · [Checks](computational/035-clone-weights/) · [日本語](research_notes/035-clone-weights/) · [Citation](preprints/035-clone-weights/CITATION.cff)

## 036 · Ball intersections and three-dimensional flats

[Ball Intersections and Three-Dimensional Flats](preprints/036-four-balls/)

Suppose compatible triples of balls meet after a bounded enlargement. The analogous assertion for four balls fails precisely when an asymptotic cone contains a copy of the three-dimensional sum norm space with an extremal radius condition. The asymptotic Jung constant for four points is then 3/4 instead of 1/2.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/036-four-balls/paper.pdf) · [Lean](lean/AutonomousMath/FourBalls/) · [Checks](computational/036-four-balls/) · [日本語](research_notes/036-four-balls/) · [Citation](preprints/036-four-balls/CITATION.cff)

## 037 · Injective hulls of subdivided grids

[Injective Hulls of Subdivided Grids with Flat Asymptotic Cones](preprints/037-grid-hulls/)

A square grid with selected vertical edges subdivided has only maximum-norm planes as asymptotic cones. Its injective hull contains every finite metric space, and one cone of the hull contains every separable metric space. Taking a ball and taking the hull in opposite orders gives the largest possible normalized Gromov–Hausdorff distance in the limit.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/037-grid-hulls/paper.pdf) · [Lean](lean/AutonomousMath/PlanarHull/) · [Checks](computational/037-grid-hulls/) · [日本語](research_notes/037-grid-hulls/) · [Citation](preprints/037-grid-hulls/CITATION.cff)

## 038 · Counting graphs from local observations

[Counting Graphs with Prescribed Rooted Balls](preprints/038-rooted-ball-counts/)

For each vertex, keep the isomorphism type of its rooted radius-$R$ ball and forget how the balls overlap. The number of compatible connected graphs up to isomorphism is polynomially bounded in the order $n$, uniformly over all observations, exactly when $R(n)=\Omega(n)$. The same threshold holds if all candidates must be trees of maximum degree three.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/038-rooted-ball-counts/paper.pdf) · [Lean](lean/AutonomousMath/RootedBallCounts/) · [Checks](computational/038-rooted-ball-counts/) · [日本語](research_notes/038-rooted-ball-counts/) · [Citation](preprints/038-rooted-ball-counts/CITATION.cff)

## 039 · Counting graphs from radius-one observations

[Counting Graphs from Lists of Vertex Neighborhoods](preprints/039-vertex-neighborhoods/)

How many connected graphs of order $n$ and maximum degree at most $d$ can give the same multiset of rooted one-neighborhoods? Put $m=\lfloor n/2\rfloor$ and $k=\min(d-2,\lfloor m/2\rfloor)$. The base-two logarithm of the maximum number of isomorphism classes is $(1+o(1))m^2H_2(k/m)$ uniformly for $3\le d\le n$, where $H_2$ is binary entropy. One list of at most $n$ allowed types gives the same leading term. A separate bound quantifies the loss for graphs far from bipartite.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/039-vertex-neighborhoods/paper.pdf) · [Lean](lean/AutonomousMath/DeckOne/) · [Checks](computational/039-vertex-neighborhoods/) · [日本語](research_notes/039-vertex-neighborhoods/) · [Citation](preprints/039-vertex-neighborhoods/CITATION.cff)

## 040 · Barycenters and the sum metric

[Prescribing Contracting Barycenters on Metric Sums](preprints/040-product-barycenters/)

On a sum of injective metric spaces, a contracting barycenter can take a prescribed value at one measure exactly when the distance inequalities against all point masses hold. If at least two factors have more than one point, every contracting barycenter acts separately on the marginals exactly when no factor admits a measure and point with a uniform positive margin in these inequalities. On a compact injective factor this test asks if the space is a single metric interval. The formal splitting proof treats a given division of a finite product of nontrivial hyperconvex factors into two groups and uses finitely supported laws. The paper also treats infinite sums and Radon measures of finite first moment.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/040-product-barycenters/paper.pdf) · [Lean](lean/AutonomousMath/ProductBarycenters/) · [Checks](computational/040-product-barycenters/) · [日本語](research_notes/040-product-barycenters/) · [Citation](preprints/040-product-barycenters/CITATION.cff)

## 041 · The space of optimal distance estimates

[Optimal Metric Estimates with Isometric Matchings](preprints/041-isometric-matchings/)

A single nonexpansive projection preserves every matching of a realization and attains the least worst-case error. For two copies, the optimal realizations have the homotopy type of a Vietoris–Rips complex of the isometry group. Every sphere of nonnegative dimension occurs. Lean verifies the metric estimates and the pattern of intersections. The final topological argument is in the manuscript.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/041-isometric-matchings/paper.pdf) · [Lean](lean/AutonomousMath/OrbitRadius/) · [Checks](computational/041-isometric-matchings/) · [日本語](research_notes/041-isometric-matchings/) · [Citation](preprints/041-isometric-matchings/CITATION.cff)

## 042 · Exactness on finite subspaces and large scale paracompactness

[Exactness on Finite Subspaces and Large Scale Paracompactness](preprints/042-finite-exactness/)

Suppose every finite subspace admits probability vectors supported within distance $S$ of their indices, subject to a common bound on variation at a given scale. On the whole space radius $2S$ suffices with the same bound. A countable example requires the factor two. A second construction controls the oscillation of all coordinates on a ball and gives affirmative answers to Problems 4.7 and 5.1 of Cencelj, Dydak and Vavpetič.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/042-finite-exactness/paper.pdf) · [Lean](lean/AutonomousMath/Exactness/) · [Checks](computational/042-finite-exactness/) · [日本語](research_notes/042-finite-exactness/) · [Citation](preprints/042-finite-exactness/CITATION.cff)

## 043 · Persistence in all dimensions

[Linear-Size Filtrations for Vietoris–Rips Persistence in All Dimensions](preprints/043-linear-rips/)

One filtration with at most $104N$ nonempty simplices approximates both Vietoris–Rips and intrinsic Čech persistence on any $N$-point metric space. The factor is of order $\sqrt{\log N}$. For each fixed positive degree, examples force this order even under a linear dimension bound at each scale. The proof uses a joint estimate for faces across all dimensions and a matching obstruction over every field.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/043-linear-rips/paper.pdf) · [Lean](lean/AutonomousMath/Rips/) · [Checks](computational/043-linear-rips/) · [日本語](research_notes/043-linear-rips/) · [Citation](preprints/043-linear-rips/CITATION.cff)

## 044 · Entropy and nonbacktracking walks

[Entropy and Bounded Cutoff Windows for Nonbacktracking Walks on Ramanujan Graphs](preprints/044-nonbacktracking-windows/)

For a connected nonbipartite Ramanujan graph of degree $d\ge3$ on $N$ vertices, start uniformly on any $k$ directed edges. The total variation transition occurs within a bounded distance of $\log_{d-1}(dN/k)$, depending only on $d$ and the target accuracy. An entropy estimate also controls the whole curve for nonuniform starts through the initial atom sizes. Lean proves the finite inequalities. The asymptotic result is in the article.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/044-nonbacktracking-windows/paper.pdf) · [Lean](lean/AutonomousMath/Entropic/) · [Checks](computational/044-nonbacktracking-windows/) · [日本語](research_notes/044-nonbacktracking-windows/) · [Citation](preprints/044-nonbacktracking-windows/CITATION.cff)

## 045 · Lipschitz dimension and Euclidean tangents

[A sharp covering threshold for Lipschitz dimension and surfaces with Euclidean tangents](preprints/045-lipschitz-dimension/)

For geodesic spaces the threshold is $t\log t$. Below it, every distance function is Lipschitz light with uniform control. At the threshold, a compact example has infinite Lipschitz dimension even on every nonempty open subset. The paper also constructs surfaces with Euclidean measured tangents.

**Partial formalization.** Lean verifies Theorem 1.1, the local obstruction and Hausdorff dimension in a coordinate construction for Theorem 1.2, and a strengthened form of Proposition 4.2 in that construction. The measured convergence argument for Theorem 1.3 depends on geometric hypotheses.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/045-lipschitz-dimension/paper.pdf) · [Lean](lean/AutonomousMath/Light/) · [Checks](computational/045-lipschitz-dimension/) · [日本語](research_notes/045-lipschitz-dimension/) · [Citation](preprints/045-lipschitz-dimension/CITATION.cff)

## 046 · Growth and visual boundaries

[Growth and uniqueness of visual boundaries of injective metric spaces](preprints/046-straight-tracking/)

Fix a metric space and choose geodesics in two different ways. Can the visual boundary change? For consistent conical bicombings on an injective space, the answer depends on how many separated points fit in a ball.

Let $P(R)$ denote the packing number at scale one in the ball of radius $R$ about a fixed point. If $\log P(R)=O(R^\alpha)$ for some $\alpha<1/2$, the identity extends to a homeomorphism of the two visual closures. A proper injective example with $\log P(R)$ of order $\sqrt R$ admits a one-point boundary and another boundary containing a Hilbert cube.

Rough isometries preserve the boundary and its asymptotic distance when either space satisfies the growth and injectivity assumptions or a higher-rank hyperbolicity condition. Lean checks versions of Theorems 1.1–1.3. It uses hyperconvexity for injectivity, finite separated sets for packing numbers and based paths for the visual closure. The third theorem uses radial path families and allows the geometric condition on either side of a rough isometry.

Version 0.1.0-rc1 · GitHub preprint · [PDF](preprints/046-straight-tracking/paper.pdf) · [Lean](lean/AutonomousMath/Bic/) · [Checks](computational/046-straight-tracking/) · [日本語](research_notes/046-straight-tracking/) · [Citation](preprints/046-straight-tracking/CITATION.cff)
