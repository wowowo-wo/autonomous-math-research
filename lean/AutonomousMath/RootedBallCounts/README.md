# Counting Graphs with Prescribed Rooted Balls

[Paper](../../../preprints/038-rooted-ball-counts/paper.pdf) · [Theorem index](../../CONTENTS.md) · [Kernel replay and axiom reports](lean-check.log) · [Finite checks](../../../computational/038-rooted-ball-counts/)

## The extremal count

[Sharp.lean](RootedBallCounts/Sharp.lean) defines `Graphs.ambiguity n R Δ` as the supremum of the attainable family sizes. A family consists of connected simple graphs on `Fin n` with maximum degree at most $\Delta$, pairwise nonisomorphic and with identical decks. [Deck.lean](RootedBallCounts/Deck.lean) matches the roots by a bijection. At each root it asks for a separate rooted isomorphism of the induced balls.

Write $q=n/R$ and $E=\min\{n\log n,q(\log n+\log^2(2q))\}$, with natural logarithms. For $n\ge 2^{20}$, $1\le R\le n/32$ and $\Delta\ge 3$, `Graphs.sharp` proves

$$
\frac{\log 2}{18\cdot 2^{20}}E
\le \log F_\Delta(n,R)
\le C(1+2\Delta+C\exp C)E,
$$

where $F_\Delta$ is the supremum above and $C$ is absolute. The proof includes finiteness and attainment in this range. Neither bound assumes the existence of a family of high-girth graphs.

[RegularSharp.lean](RootedBallCounts/RegularSharp.lean) proves the corresponding bounds for the maximum over connected $d$-regular graphs. In `Graphs.regular_sharp` the assumptions are $d\ge 3$, $nd$ even, $n\ge\max\{8d(d+1),4d\cdot2^{20}\}$ and $1\le R\le n/(768d)$. The upper constant is the one above with $\Delta=d$. In the lower constant $2^{20}$ is replaced by $24d(24d+1)^2\cdot2^{20}$. The proof constructs the required order, including the correction for divisibility.

## Locating and counting the candidates

* [DictionaryBound.lean](RootedBallCounts/DictionaryBound.lean) allows a list of at most $n$ rooted types. `Graphs.dictionary_bound` uses membership alone. `Graphs.deck_bound` applies this to an exact deck.
* [Median.lean](RootedBallCounts/Median.lean) shortens three geodesics while preserving a chosen weighted median. [Packing.lean](RootedBallCounts/Packing.lean) controls the complementary case. [UpperRecovery.lean](RootedBallCounts/UpperRecovery.lean) verifies edge recovery from the recorded identifications.
* [LowerUniform.lean](RootedBallCounts/LowerUniform.lean) gives a family of subcubic trees at each prescribed order and radius in the range above. [LowerSharp.lean](RootedBallCounts/LowerSharp.lean) combines it with a construction using finite graphs and permutations to obtain the full subcubic lower bound.
* [Threshold.lean](RootedBallCounts/Threshold.lean) proves `Graphs.output_threshold` for **every** integer sequence $1\le R(n)\le n$. The maximum number of realizations is polynomially bounded exactly when $R(n)=\Omega(n)$. The theorem covers all connected graphs and, separately, trees of maximum degree three.

## Additional results and their scope

* [FixedRadius.lean](RootedBallCounts/FixedRadius.lean) proves $\log\max\{1,N\}\le 10n^{1+1/R}\log n$ for a list or a deck, with no degree bound, $n\ge2$ and $R\ge1$. [SheetCount.lean](RootedBallCounts/SheetCount.lean) gives the lower construction over a connected base with no cycles of length at most $2R+1$. The applications to finite geometries for $R=2,3,5$ are in the paper.
* [UpperMinor.lean](RootedBallCounts/UpperMinor.lean) derives the bound for a class with the stated separator and padded partition properties. The paper invokes external theorems to obtain these hypotheses for graphs excluding a fixed clique minor. This part permits disconnected graphs and explicitly checks reachability.
* [Decision.lean](RootedBallCounts/Decision.lean) proves `Assembly.isomorphism_reduction`. For every $R\ge2$, two input graphs are isomorphic exactly when the constructed input admits a connected realization. Both the list and the deck versions are covered. The enumeration algorithms, the reverse Turing reduction and their running times are paper arguments.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib). From the repository root run

```sh
python3 verify.py 038 --lean /path/to/lean
```

The verifier builds the sources in a fresh directory, replays the modules with `leanchecker` and checks the axioms of the listed declarations. [Main.lean](RootedBallCounts/Main.lean) imports the full library. The declaration names on this page omit the `RootedBallCounts` prefix. See the [AI disclosure](../../../AI_DISCLOSURE.md) for the status of human review.
