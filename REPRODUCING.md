# Reproducing the results

Python 3.10 or later suffices for `python verify.py --quick` (file integrity) and `python verify.py --tests` (also independent computations). Both commands cover all results unless you specify a result number.

## Results 003–005

Each result has its own Lake project and a pinned Lean 4.33.1 and mathlib environment. Install the toolchain with elan. For example, run the following from the repository root for 003.

```sh
cd lean/AutonomousMath/MarkovTest
lake exe cache get
cd ../../..
python verify.py 003
```

For 004 substitute [PlanarLocal](lean/AutonomousMath/PlanarLocal/), and for 005 use [Tetrahedron](lean/AutonomousMath/Tetrahedron/). The three manifests have the same mathlib revision. To reuse one prepared cache for all three, specify the packages directory. After the [Mathlib setup for 011, 013 and 016–046](#mathlib) and with both Lean versions installed, the following command rebuilds all results.

```sh
python verify.py --lean /path/to/4.36.0/bin/lean --lean433 /path/to/4.33.1/bin/lean --packages lean/AutonomousMath/MarkovTest/.lake/packages
```

Each verifier builds fresh modules, checks the SHA-256 hashes of the submissions and checks their axiom reports. [MarkovTest](lean/AutonomousMath/MarkovTest/) contains one proof. PlanarLocal links six independent submissions, so its run may be long. Tetrahedron verifies the explicit example. Its perturbation argument appears only in the paper.

## Results 001–002 and 006–046

Run these commands from the repository root with Python 3.10 or later and Lean 4.36.0. Only 011, 013 and 016–046 in this group require [Mathlib](#mathlib). Select a result number such as `001` or `002` immediately after `verify.py` to check just one result. Without an identifier, a full run also needs the 4.33.1 environment above.

```sh
python verify.py --quick
python verify.py --tests
python verify.py 001 --lean /path/to/lean
```

The first command compares each result's files with its SHA-256 manifest. The second also runs the Python tests. The last runs both checks and compiles the proofs in empty temporary directories, checking the reported axioms. Supply the actual path to the Lean executable.



* Lights Out checks the first seven members of the family and computes ranks directly for the first three. The separate counterexample script prints pairs (56, 0), (170, 36) and (3248, 36).
* Spider tests check 744 books and 93,480 allocations, 1,440 rank cases, and 898 small trees plus five additional examples against a separate calculation. Try `python computational/002-spider-cooling/src/spider.py 2 5 5 5` for an example with cooling number 8.
* [Lights Out verifier](lean/AutonomousMath/LightsOut/verify.py) builds 13 modules. The counterexample uses compiled `native_decide` computations for 56 and 3248, so it also relies on Lean's compiler and runtime. The infinite family proof avoids these computations.
* [Spider verifier](lean/AutonomousMath/SpiderCooling/verify.py) builds 74 modules including three shared modules from the original P63 collection. The proof uses only standard Lean axioms. The correspondence between counted operations and a word RAM is explained in the [cost audit](lean/AutonomousMath/SpiderCooling/CLOCK.md). Lean does not certify the Python implementation or its running time.


## Mathlib

011, 013 and 016–046 each have a separate Lake package. Their manifests pin Mathlib v4.36.0. With the matching Lean and Lake on PATH, run the following from the repository root for 011. Replace the directory and result number for 013 (`Minesweeper`), 016 (`FlowTransport`), 017 (`Multicoloring`), 018 (`RankFour`), 019 (`DimensionGrowth`), 020 (`ComponentCosts`), 021 (`HellyGap`), 022 (`TripleReports`), 023 (`HubLabels`), 024 (`Hierarchy`), 025 (`PlaneFit`), 026 (`MergeRanks`), 027 (`IntervalLink`), 028 (`ShiftGraphs`), 029 (`Recover`), 030 (`MeanTree`), 031 (`LevelTrees`), 032 (`CompletionSets`), 033 (`SumRank`), 034 (`Quasiflats`), 035 (`RobustWeights`), 036 (`FourBalls`), 037 (`PlanarHull`), 038 (`RootedBallCounts`), 039 (`DeckOne`), 040 (`ProductBarycenters`), 041 (`OrbitRadius`), 042 (`Exactness`), 043 (`Rips`), 044 (`Entropic`), 045 (`Light`) or 046 (`Bic`). Results 017–046 also require the accompanying Lean 4.36.0 `leanchecker` binary beside `lean`. Their verifiers run separate kernel replays. Set `PROOF_JOBS=1` to reduce memory use.

```sh
cd lean/AutonomousMath/GridTriangles
lake exe cache get
cd ../../..
python verify.py 011 --lean /path/to/lean
```

The first run needs network access and disk space for dependencies. To share an existing build of the same pinned dependencies, set `RESEARCH_PACKAGES` to the absolute path of its `.lake/packages` directory instead. Leave it unset to use each local package. The remaining 4.36.0 projects build from Lean's standard distribution. Use `cd lean` and `lake build Patrol` for an example Lake build. For clean builds, digest checks and axiom reports use the Python verifier.

## Manuscripts

Run `tectonic paper.tex` from the relevant preprint directory. Run `tectonic overview.tex` at the root to rebuild the overview. Tectonic may need access to its package bundle on the first run.
