# Finite checks for Counting Graphs with Prescribed Rooted Balls

Run `python3 check.py` from this directory, or `python3 verify.py 038 --tests` from the repository root to check the hashes as well. The program uses only the Python standard library.

| Test | Cases | What is compared |
| --- | ---: | --- |
| Identifying vertices | 37,677 | Edges recovered from numbered local graphs and links, compared with the original connected graph for each partition |
| Choosing a radius | 24,996 | Thresholds and ratios in the one-step bound, using integer arithmetic |
| Restoring components | 5,405 | Graph and radius pairs on one to five vertices, including disconnected graphs and repeated components |
| Trees with a common deck | 4 families | Canonical tree encodings and multisets of rooted encodings |
| Regular graphs | 4 pairs | Rooted induced balls after converting two trees to regular graphs and adjusting their order |
| Subdivided graphs | 6 | Two cubic cores at three padding lengths and two radii |
| Tails | 6 | Deck comparison and recovery of the core by deleting leaves |
| Reflections | 12,286 | Distinct reduced words through length twelve |
| Growth | 3,807 | Graph and radius pairs for the induced fragment decoder |
| Weighted medians | 229,014 | Choices of shortened paths |
| Two-sheeted graphs | 10,688 | Rooted comparisons over signed cycles of lengths six and eight |

## The four families of trees

The program finds the center or centers of each tree from its adjacency list. It sorts the encodings of the branches recursively, so the tree comparison does not depend on the original ordering of the path. The deck comparison uses every vertex as a root, including the leaves.

| Vertices | Radius | Distinct unrooted trees | Distinct decks |
| ---: | ---: | ---: | ---: |
| 62 | 3 | 4 | 1 |
| 84 | 2 | 18 | 1 |
| 81 | 1 | 48 | 1 |
| 176 | 2 | 1,944 | 1 |

## Checking the regular construction

For each pair the program checks that the original trees are nonisomorphic. It then constructs two regular graphs and compares their rooted induced balls by testing isomorphism within groups of matching signatures.

| Vertices | Degree | Radius | Rooted types in the common deck |
| ---: | ---: | ---: | ---: |
| 1,924 | 3 | 2 | 10 |
| 2,416 | 3 | 3 | 21 |
| 2,570 | 4 | 2 | 13 |
| 4,018 | 5 | 3 | 22 |

The table counts local types. The separate proof of recovery from the regular graph is in [Lean](../../lean/AutonomousMath/RootedBallCounts/RootedBallCounts/LowerChainRecover.lean).

## Scope

These are sizes of specific families. The checks do not determine the maximum family size, establish an asymptotic estimate or verify the translation between the [paper](../../preprints/038-rooted-ball-counts/paper.pdf) and [Lean](../../lean/AutonomousMath/RootedBallCounts/).
