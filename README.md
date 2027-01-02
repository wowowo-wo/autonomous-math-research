# Autonomous Mathematical Research

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X)

This repository pairs mathematical manuscripts with Lean proofs and independent computational checks. Results have stable identifiers across revisions. [History](history.md) records when they appeared.

**Verification status.** Results 001–002 and 006–046 use Lean 4.36.0. Results 003–005 archive proofs accepted on Prove2Me under Lean 4.33.1. No human has verified the results or checked that the formal statements match the original questions. OpenAI Codex assisted with the first five articles and conducted the research and writing for 006–015 and 017–046 under human direction. For [016](preprints/016-flow-transport/), Lean checks the existence, quality and size bound. The running-time guarantee is outside the formalization. See [disclosure and limits](AI_DISCLOSURE.md).

[Preprints](preprints/) · [利用ガイド / Usage](USAGE.md) · [AI agent instructions](AGENTS.md)

## Research

| ID | Question | Manuscript | Lean |
| --- | --- | --- | --- |
| 001 | [Which square Lights Out boards have nullity two?](preprints/001-lights-out/) | [PDF](preprints/001-lights-out/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25697964) | [LightsOut](lean/AutonomousMath/LightsOut/) |
| 002 | [How long can a spider graph take to cool?](preprints/002-spider-cooling/) | [PDF](preprints/002-spider-cooling/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698018) | [SpiderCooling](lean/AutonomousMath/SpiderCooling/) |
| 003 | [Testing Symmetric Markov Chains from One Trajectory with O(n/ε) Transitions](preprints/003-markov/) | [PDF](preprints/003-markov/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698267) | [MarkovTest](lean/AutonomousMath/MarkovTest/) |
| 004 | [Local Neighborhoods Determine Planar Graphs up to Small Edit Distance](preprints/004-planar/) | [PDF](preprints/004-planar/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698285) | [PlanarLocal](lean/AutonomousMath/PlanarLocal/) |
| 005 | [A two-vertex quasigeodesic that misses part of the joining edge](preprints/005-tetrahedron/) | [PDF](preprints/005-tetrahedron/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698290) | [Tetrahedron](lean/AutonomousMath/Tetrahedron/) |
| 006 | [How far must a patrol reach on a grid, and do triods detect every large chordal radius?](preprints/006-patrol/) | [PDF](preprints/006-patrol/paper.pdf) | [Patrol](lean/AutonomousMath/Patrol/) |
| 007 | [Can one invisible-robber patrol achieve the full-information capture radius?](preprints/007-reversible-patrol/) | [PDF](preprints/007-reversible-patrol/paper.pdf) | [ReversiblePatrol](lean/AutonomousMath/ReversiblePatrol/) |
| 008 | [How much can a lexicographic product increase the cooling number?](preprints/008-cooling/) | [PDF](preprints/008-cooling/paper.pdf) | [Cooling](lean/AutonomousMath/Cooling/) |
| 009 | [How many stacks are necessary on narrow hexagonal parallelograms?](preprints/009-hexagonal/) | [PDF](preprints/009-hexagonal/paper.pdf) | [Hexagonal](lean/AutonomousMath/Hexagonal/) |
| 010 | [What can rule 57 compute if each site must update once per sweep?](preprints/010-rule57/) | [PDF](preprints/010-rule57/paper.pdf) | [Rule57](lean/AutonomousMath/Rule57/) |
| 011 | [How far can a grid triangle extend beyond its grid?](preprints/011-grid-triangles/) | [PDF](preprints/011-grid-triangles/paper.pdf) | [GridTriangles](lean/AutonomousMath/GridTriangles/) |
| 012 | [Can a noncrossing glider fail to be pure?](preprints/012-strands/) | [PDF](preprints/012-strands/paper.pdf) | [Strands](lean/AutonomousMath/Strands/) |
| 013 | [How many fours or sevens can a fixed number of mines produce on the square lattice?](preprints/013-minesweeper/) | [PDF](preprints/013-minesweeper/paper.pdf) | [Minesweeper](lean/AutonomousMath/Minesweeper/) |
| 014 | [Which of ten conjectured obstructions to timed crossover actually prevent it?](preprints/014-timed-gates/) | [PDF](preprints/014-timed-gates/paper.pdf) | [TimedGates](lean/AutonomousMath/TimedGates/) |
| 015 | [How many distinct row-plus-column sums can occur at empty cells?](preprints/015-row-column-mines/) | [PDF](preprints/015-row-column-mines/paper.pdf) | [RowColumnMines](lean/AutonomousMath/RowColumnMines/) |
| 016 | [How small can a graph preserving simultaneous terminal flows be?](preprints/016-flow-transport/) | [PDF](preprints/016-flow-transport/paper.pdf) | [FlowTransport](lean/AutonomousMath/FlowTransport/) |
| 017 | [When do colors, subspaces and fitting matrices attain the same optimum?](preprints/017-multicoloring/) | [PDF](preprints/017-multicoloring/paper.pdf) | [Multicoloring](lean/AutonomousMath/Multicoloring/) |
| 018 | [Can a graph miss fractional rank four by exactly 1/d at every size d?](preprints/018-rank-four/) | [PDF](preprints/018-rank-four/paper.pdf) | [RankFour](lean/AutonomousMath/RankFour/) |
| 019 | [How large a cover radius forces a bounded coloring?](preprints/019-dimension-growth/) | [PDF](preprints/019-dimension-growth/paper.pdf) | [DimensionGrowth](lean/AutonomousMath/DimensionGrowth/) |
| 020 | [When can the coefficient field change the cost of approximating connected components?](preprints/020-component-costs/) | [PDF](preprints/020-component-costs/paper.pdf) | [ComponentCosts](lean/AutonomousMath/ComponentCosts/) |
| 021 | [How well do equal-radius balls control the Helly gap of a graph?](preprints/021-helly-gap/) | [PDF](preprints/021-helly-gap/paper.pdf) | [HellyGap](lean/AutonomousMath/HellyGap/) |
| 022 | [How accurately can we recover a metric from the two shortest distances in each triple?](preprints/022-triple-reports/) | [PDF](preprints/022-triple-reports/paper.pdf) | [TripleReports](lean/AutonomousMath/TripleReports/) |
| 023 | [Can one search order match the expected cost of a random order within a constant factor for every target?](preprints/023-component-search/) | [PDF](preprints/023-component-search/paper.pdf) | [HubLabels](lean/AutonomousMath/HubLabels/) |
| 024 | [How much can a hierarchy increase the average size of customizable hub labels?](preprints/024-customizable-hubs/) | [PDF](preprints/024-customizable-hubs/paper.pdf) | [Hierarchy](lean/AutonomousMath/Hierarchy/) |
| 025 | [Can we fit planar distances within a constant factor of the minimum additive error in polynomial time?](preprints/025-planar-fitting/) | [PDF](preprints/025-planar-fitting/paper.pdf) | [PlaneFit](lean/AutonomousMath/PlaneFit/) |
| 026 | [Which merge times on samples of a fixed size suffice to recover a metric within a bounded factor?](preprints/026-merge-ranks/) | [PDF](preprints/026-merge-ranks/paper.pdf) | [MergeRanks](lean/AutonomousMath/MergeRanks/) |
| 027 | [How many edges preserve single linkage on every interval of an ordered metric space?](preprints/027-interval-linkage/) | [PDF](preprints/027-interval-linkage/paper.pdf) | [IntervalLink](lean/AutonomousMath/IntervalLink/) |
| 028 | [When do two colors suffice to bound component diameters in a family of shift graphs?](preprints/028-shift-graphs/) | [PDF](preprints/028-shift-graphs/paper.pdf) | [ShiftGraphs](lean/AutonomousMath/ShiftGraphs/) |
| 029 | [How many distances must we measure to recover an unknown metric?](preprints/029-adaptive-reconstruction/) | [PDF](preprints/029-adaptive-reconstruction/paper.pdf) | [Recover](lean/AutonomousMath/Recover/) |
| 030 | [How well can a tree fit similarities with small average hyperbolicity?](preprints/030-average-hyperbolicity/) | [PDF](preprints/030-average-hyperbolicity/paper.pdf) | [MeanTree](lean/AutonomousMath/MeanTree/) |
| 031 | [How accurately do minimum spanning trees on demand endpoints determine the cost of a Steiner forest?](preprints/031-steiner-forests/) | [PDF](preprints/031-steiner-forests/paper.pdf) | [LevelTrees](lean/AutonomousMath/LevelTrees/) |
| 032 | [How far can the set of metric completions move when the observed distances change?](preprints/032-metric-completions/) | [PDF](preprints/032-metric-completions/paper.pdf) | [CompletionSets](lean/AutonomousMath/CompletionSets/) |
| 033 | [Can the tropical ranks of two matrices bound the tropical rank of their ordinary sum?](preprints/033-tropical-rank/) | [PDF](preprints/033-tropical-rank/paper.pdf) | [SumRank](lean/AutonomousMath/SumRank/) |
| 034 | [Does every free abelian subgroup preserve a quasiflat with constants depending only on its rank?](preprints/034-equivariant-quasiflats/) | [PDF](preprints/034-equivariant-quasiflats/paper.pdf) | [Quasiflats](lean/AutonomousMath/Quasiflats/) |
| 035 | [Can a weighting rule limit the effect of near duplicates independently of the sample size?](preprints/035-clone-weights/) | [PDF](preprints/035-clone-weights/paper.pdf) | [RobustWeights](lean/AutonomousMath/RobustWeights/) |
| 036 | [When does the intersection property for three balls extend to four at large scales?](preprints/036-four-balls/) | [PDF](preprints/036-four-balls/paper.pdf) | [FourBalls](lean/AutonomousMath/FourBalls/) |
| 037 | [What can the injective hull contain if every asymptotic cone of a graph is a plane?](preprints/037-grid-hulls/) | [PDF](preprints/037-grid-hulls/paper.pdf) | [PlanarHull](lean/AutonomousMath/PlanarHull/) |
| 038 | [How many connected graphs can have the same rooted neighborhoods?](preprints/038-rooted-ball-counts/) | [PDF](preprints/038-rooted-ball-counts/paper.pdf) | [RootedBallCounts](lean/AutonomousMath/RootedBallCounts/) |
| 039 | [How much ambiguity remains when every vertex reveals its neighbors and the edges among them?](preprints/039-vertex-neighborhoods/) | [PDF](preprints/039-vertex-neighborhoods/paper.pdf) | [DeckOne](lean/AutonomousMath/DeckOne/) |
| 040 | [Which points can serve as the barycenter of a given measure on a metric sum?](preprints/040-product-barycenters/) | [PDF](preprints/040-product-barycenters/paper.pdf) | [ProductBarycenters](lean/AutonomousMath/ProductBarycenters/) |
| 041 | [How complicated can the set of optimal metric estimates be?](preprints/041-isometric-matchings/) | [PDF](preprints/041-isometric-matchings/paper.pdf) | [OrbitRadius](lean/AutonomousMath/OrbitRadius/) |
| 042 | [Can exactness be tested on finite subspaces?](preprints/042-finite-exactness/) | [PDF](preprints/042-finite-exactness/paper.pdf) | [Exactness](lean/AutonomousMath/Exactness/) |
| 043 | [How many simplices suffice to approximate persistence in all dimensions?](preprints/043-linear-rips/) | [PDF](preprints/043-linear-rips/paper.pdf) | [Rips](lean/AutonomousMath/Rips/) |
| 044 | [When does counting paths predict mixing for nonbacktracking walks?](preprints/044-nonbacktracking-windows/) | [PDF](preprints/044-nonbacktracking-windows/paper.pdf) | [Entropic](lean/AutonomousMath/Entropic/) |
| 045 | [How fast must covering numbers grow for Lipschitz dimension to exceed one?](preprints/045-lipschitz-dimension/) | [PDF](preprints/045-lipschitz-dimension/paper.pdf) | [Light](lean/AutonomousMath/Light/) · partial |
| 046 | [When is the visual boundary of an injective space independent of the chosen geodesics?](preprints/046-straight-tracking/) | [PDF](preprints/046-straight-tracking/paper.pdf) | [Bic](lean/AutonomousMath/Bic/) · Thms. 1.1–1.3 |

[Overview](overview.pdf) · [Catalogue](CONTENTS.md) · [Reproduction guide](REPRODUCING.md) · [Licenses](LICENSE.md)

45件の[日本語解説・検証手順・引用情報](USAGE.md)をまとめています。

## Verification and citation

Run `python verify.py --quick` to check file integrity. Run `python verify.py --tests` for the independent checks. Follow the [reproduction guide](REPRODUCING.md) to rebuild each proof with its matching toolchain.

Each preprint has its own `CITATION.cff`. Use the [repository citation](CITATION.cff) for the collection as a whole.
