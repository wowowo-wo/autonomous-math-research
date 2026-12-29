# Stability of Metric Completions from Interval Data

[Paper 032](../../../preprints/032-metric-completions/) · [Declarations](../../CONTENTS.md#032--stability-of-metric-completions-from-interval-data) · [Replay log](lean-check.log)

## What the proofs cover

A completion here is a strict metric. The proofs express sup distances by tests at every nonnegative finite radius. [Entry.lean](CompletionSets/Entry.lean) produces sharp envelopes from feasible readings with connected observation graph. The envelope theorems take sharp bounds as inputs, including on infinite sets.

* Theorem 1.1 follows from [Transfer.lean](CompletionSets/Transfer.lean) and [Projection.lean](CompletionSets/Projection.lean). [SharpProjection.lean](CompletionSets/SharpProjection.lean) proves sharpness of two. [Geodesic.lean](CompletionSets/Geodesic.lean) also proves an interpolation result.
* Theorem 1.2 uses [Implications.lean](CompletionSets/Implications.lean) for the family bound and [Greatest.lean](CompletionSets/Greatest.lean) for the greatest completions. The latter require connectivity. The finite test for simultaneous pair budgets in Section 4 uses both the shortcut and line constructions.
* For Theorem 3.1, [Approximate.lean](CompletionSets/Approximate.lean) covers tests allowing arbitrarily small slack and positive scaling. [Infinite.lean](CompletionSets/Infinite.lean) gives an obstruction when there is no uniform positive lower bound.
* [Center.lean](CompletionSets/Center.lean) proves the path formula and gives both greatest centers at a feasible radius. [CenterWidth.lean](CompletionSets/CenterWidth.lean) gives the finite width bounds.
* [Correspondence.lean](CompletionSets/Correspondence.lean) covers the fixed correspondence in Theorem 6.1 via two surjections. Minimization over correspondences, the extension to pseudometric families and algorithmic claims are outside this development.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 032 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
