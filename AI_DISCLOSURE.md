# AI assistance and verification

OpenAI Codex assisted with problem selection, mathematical exploration, proof development, Lean formalization, Python tests and manuscript preparation. Ryo Fukano is the credited author.

Lean 4.36.0 checked 001–002 and 006–039. Prove2Me accepted 003–005 with Lean 4.33.1. No human has verified the results.

For 001–002, two details affect the interpretation. The Lights Out counterexample relies on compiled computations for two finite boards. The spider theorem bounds the cost recorded by the formal algorithm. The [word RAM analysis](lean/AutonomousMath/SpiderCooling/CLOCK.md) is a separate written argument.

For 003, the bound counts transitions, and exhaustive search may be expensive. The proof in 004 uses a different intermediate partition procedure from the formal submissions. For 005, only the explicit example is formalized. The family and perturbation corollary have a separate geometric proof.

The [verification guide](REPRODUCING.md) explains how to rebuild the proofs and run the independent Python checks. The Python programs themselves have not been formally verified.

## Preprints 006–015

Ryo Fukano directed the project and is the named author. OpenAI Codex conducted the searches, devised arguments, wrote the formalizations and tests, and prepared the papers. The literature searches do not establish novelty. These preprints are available for review on GitHub with no DOI.

The [theorem catalogue](lean/CONTENTS.md) gives the exact declarations. For 006, 009, 010, 011, 012 and 013, specific finite computations use `native_decide` and depend on Lean's compiler and runtime. Other parts of the same articles can have smaller trust requirements. Consult each build log. The geometric interpretation in 011 and the passage from diagrams to ordered tracks in 012 include arguments in prose.

## Preprint 016

Ryo Fukano provided the manuscript. OpenAI Codex assisted in developing the arguments, preparing the text and writing the Lean proofs and independent checks. [Theorem 1.1](preprints/016-flow-transport/paper.pdf) has a formally verified existence, quality and size guarantee. The finite transport theorem is also formalized. The deterministic running-time claim for rational input has a written proof in Section 5 and remains outside the formalization. The [proof guide](lean/AutonomousMath/FlowTransport/) explains the differences in the proofs. Independent human review is pending.

## Preprints 017–039

Ryo Fukano directed the research. OpenAI Codex developed the mathematical arguments, wrote the papers, formalized the results and implemented the checks. The papers identify related work, including prior results on coloring and fitting ranks. No independent human assessment of the proofs, correspondence, novelty or priority is recorded.

* [017](lean/AutonomousMath/Multicoloring/) verifies the simultaneous cost formula and explicit period and onset examples. The general graph size, regularity and geometry guarantees and the bounded-treewidth upper bounds have written proofs.
* [018](lean/AutonomousMath/RankFour/) verifies the 274-vertex example and the attainment classification for graphs encoding signed word equations. The effective undecidability argument, the geometry of the connected construction and the infinite-family maximum formula have written proofs.
* [019](lean/AutonomousMath/DimensionGrowth/) verifies Theorems 1.3 and 1.5 and local bounds underlying Proposition 3.4. Theorem 1.2 on dimension growth for a connected graph of maximum degree three has a written proof. The formalization uses longest common contiguous substrings for distances within word blocks.
* [020](lean/AutonomousMath/ComponentCosts/) verifies Theorems 1.1–1.3 and the fixed-size comparisons of Theorem 1.4 in terms of equation solvability, including the representation criterion in Corollary 7.1. The translation to existential sentences and the limiting comparison by characteristic have written proofs.
* [021](lean/AutonomousMath/HellyGap/) Codex developed the proofs and examples, wrote the paper and implemented the Lean library and finite checks. The Lean arguments use integer radii on graphs and a subdivision construction for the general diameter lower bound. The VC dimension and minor exclusion arguments have written proofs.
* [022](lean/AutonomousMath/TripleReports/) Codex developed the arguments, wrote the paper and implemented the Lean proofs and finite checks. The formalization uses multiplicative inequalities and a transcript condition for the adaptive lower bound. The algorithmic complexity statements have written proofs.
* [023](lean/AutonomousMath/HubLabels/) Codex developed the arguments, wrote the paper and implemented the Lean library and finite checks. The formalization uses reachability in a rank threshold graph and ancestor sets. The randomized separator guarantee and the running times have written arguments.
* [024](lean/AutonomousMath/Hierarchy/) Codex developed the argument, wrote the manuscript and produced the Lean proofs and checks. The pointwise proof reuses the component search and weight updates of 023. Lean verifies the cost inequalities and an explicit list length. The complexity analysis is in the paper.
* [025](lean/AutonomousMath/PlaneFit/) Codex developed the proof, wrote the manuscript, formalized the geometric estimate and the approximation guarantee, and wrote the rational implementation and tests. The graph algorithms and bit complexity have written proofs. No priority claim is implied.
* [026](lean/AutonomousMath/MergeRanks/) Codex developed the arguments and wrote the paper, formalization and finite checks. The scaled supremum argument and exact triple case overlap with 022. Lean covers the classification and the mathematical decoder. The complexity analysis is in the paper.
* [027](lean/AutonomousMath/IntervalLink/) Codex developed the proofs, the displacement metric, the packing argument, the text, the Lean sources and the tests. The quotient and presentation lemmas adapt material from 020. The finite bounds cover arbitrary coefficient fields and any number of copies. The paper explains the asymptotic interpretation.
* [028](lean/AutonomousMath/ShiftGraphs/) Codex prepared the results, paper, formal proofs and finite tests. The work builds on the word examples in 019 and on distributed coloring. The local theorem for balls and the connected example with Property A have written proofs. The Lean examples use cyclic layers.
* [029](lean/AutonomousMath/Recover/) Codex prepared the proofs, manuscript and finite checks. The upper and lower bounds use the same Lean model of randomized queries. The extension to general random tapes and the additional conclusions on simultaneous parameter orders are written arguments.
* [030](lean/AutonomousMath/MeanTree/) Codex developed the proofs, manuscript and computations. Lean verifies the finite estimates for similarities and distances and the finite lower bounds. The passage to a measurable space, the realization by weighted graphs and the running time are proved in the paper.
* [031](lean/AutonomousMath/LevelTrees/) Codex developed the proofs, manuscript and computations. Lean covers the finite bounds, the asymptotic order of the parameter and the deterministic effect of relative errors in tree weights. The randomized estimator, its success probability and running time are treated in the paper.
* [032](lean/AutonomousMath/CompletionSets/) Codex developed the proofs, manuscript and computations. Lean covers the results for metrics, including the weight criterion, sharp observation bounds and minimax estimates. The extension to pseudometric completion families and the algorithmic discussion are in the paper.
* [033](lean/AutonomousMath/SumRank/) Codex developed the proofs, manuscript and computations. Lean proves the assignment bounds, the error formulas and the permutation tests for the geometric results. The rank criteria of Jørgensen and Lang and their geometric applications are used in the paper.
* [034](lean/AutonomousMath/Quasiflats/) Codex developed the proof, manuscript and computations. Lean verifies the grid theorem, the invariant subspace with constant 2√n and the linear cube inequality. The paper proves the sharp infimum, the finite extension result and the exact flat theorem.
* [035](lean/AutonomousMath/RobustWeights/) Codex developed the construction, proofs, manuscript and computations. Lean checks the uniform upper bounds and the query lower bound. The examples proving sharpness and the quadratic running time are in the paper.
* [036](lean/AutonomousMath/FourBalls/) Codex developed the proofs, manuscript, formalization and tests. Lean checks the radius estimates, cone characterization and asymptotic Jung constants. Optimality of the retraction constant and the graph application are proved in the paper.
* [037](lean/AutonomousMath/PlanarHull/) Codex developed the examples, proofs, manuscript, formalization and finite checks. Lean checks the unit graph, the plane and universality results, and the limiting distance between the two balls. The embedding that identifies the graph plane with the constant functions is proved in the text.
* [038](lean/AutonomousMath/RootedBallCounts/) Codex developed the proofs, manuscript, Lean formalization and finite checks. Lean checks the two-sided estimates for bounded-degree and regular graphs, the polynomial threshold and the reduction from graph isomorphism. The minor-free argument uses two structural inputs established in the literature. The running times of the enumeration algorithms are proved in the paper.
* [039](lean/AutonomousMath/DeckOne/) Codex developed the proofs, manuscript, Lean formalization and finite checks. Lean verifies the uniform entropy estimate for both types of input and a stability bound on labeled graphs. The decoder checks exercise a finite sample. No human has verified the correspondence between the formalization and the paper.

The logs record a clean build, standard-axiom audits of selected declarations and kernel replay of each module. The independent finite checks do not certify the infinite families.
