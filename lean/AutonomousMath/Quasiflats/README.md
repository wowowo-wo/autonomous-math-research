# Equivariant Quasiflats in Spaces with Barycenters

[Paper 034](../../../preprints/034-equivariant-quasiflats/) · [Declarations](../../CONTENTS.md#034--equivariant-quasiflats-in-spaces-with-barycenters) · [Replay log](lean-check.log)

## What the proofs cover

[Action.lean](Quasiflats/Action.lean) specifies a metric, an isometric action of the integer lattice, equivariant symmetric barycenters and the uniform bound on the number of elements with small displacement. The subgroup has already been identified with the lattice. The space is nonempty and may be incomplete.

[Stable.lean](Quasiflats/Stable.lean) gives the stable length limit and equivalence of uniform properness with finiteness of every length ball. The finite smoothing argument in [Mean.lean](Quasiflats/Mean.lean) and the estimates in [Global.lean](Quasiflats/Global.lean) give Theorem 1.3 in [Embedding.lean](Quasiflats/Embedding.lean), with the factor $1+\varepsilon/q$ in the upper bound.

[Invariant.lean](Quasiflats/Invariant.lean) gives the invariant subspace in Proposition 3.2, an additive translation action containing a rectangular grid and a $2\sqrt n$ bi-Lipschitz map with $\delta$-dense image for any $\delta>0$. [Cube.lean](Quasiflats/Cube.lean) proves the linear obstruction $n\le K^4$ from the axis and sign inequalities. The passage from quasi-isometries to linear maps, the optimal constant, the results for finite extensions and the exact flat theorem are in the text.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 034 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
