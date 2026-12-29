# Prescribing the Sizes of Optimal Multicolorings and Graph Representations

[Research note 017](../../../preprints/017-multicoloring/) · Lean 4.36.0 · Mathlib v4.36.0

## Reading the statements

The relation $U$ is the adjacency relation of the conflict graph $H$. In [Minrank](Multicoloring/Minrank.lean), `BlockFit K U d n` requires identity diagonal blocks, zero blocks on conflicts and rank at most $n$. The fitted graph is the complement. [Palette](Multicoloring/Palette.lean) assigns a set of $d$ colors to each vertex, and [Ortho](Multicoloring/WireProjective.lean) quantifies over finite-dimensional inner product spaces. The latter uses `RCLike`, covering both real and complex scalars.

1. [Profile](Multicoloring/KneserProfile.lean) specifies all three feasibility tests at every budget. [Classification](Multicoloring/PaletteDifference.lean) quantifies over a single finite graph before the field. For necessity it cancels two comparable lists of color supports with identical excess.
2. [ProductMinima](Multicoloring/ProductMinima.lean) states three separate minimum tests on the original Kneser product. The clique bound and the [projection decomposition](Multicoloring/KneserRigidity.lean) give necessity. [Stretch](Multicoloring/Stretch.lean) introduces the one-unit slack outside the monoid.
3. [KneserRegular](Multicoloring/KneserRegular.lean) preserves the profile at rate four with degree five. [Six](Multicoloring/Six.lean) specializes it to multiples of six.
4. [ArithmeticExtremes](Multicoloring/ArithmeticExtremes.lean) gives orders $12+43h$ and $107+43h$ and bag sizes at most 55 and 150. [ExamplePeriods](Multicoloring/ExamplePeriods.lean) proves the period $2^h$ for the first family and onset $2^h$ for the second when $h>0$. These are variants of the paper's examples before regularization. They include the diagonal pairs of ports and encode an inequality with a slack variable.

The general size, degree, connectivity and metric conclusions of Theorem 1.2 and the general treewidth upper bounds have written proofs. See the formal scope paragraph in the paper.

## Rebuild

From this directory with the pinned toolchain on PATH, run

```sh
lake exe cache get
lake build Multicoloring
python3 verify.py "$(command -v lean)"
```

Import `Multicoloring.Main` for the entire library. The [verifier](verify.py) compiles the sources in an empty directory, audits the selected declarations and replays each module in its own Lean kernel process. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. Set `PROOF_JOBS=1` to run serially. See the [log](lean-check.log) and [repository instructions](../../../REPRODUCING.md#mathlib) for sharing a Mathlib cache and checking the file hashes.
