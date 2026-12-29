# Adaptive Reconstruction of Finite Metrics

[Paper](../../../preprints/029-adaptive-reconstruction/paper.pdf) · [Theorem index](../../CONTENTS.md#029--adaptive-reconstruction-of-finite-metrics) · [Replay log](lean-check.log) · [Finite checks](../../../computational/029-adaptive-reconstruction/)

## The two theorems

* [Strategy.lean](Recover/Strategy.lean) proves `Recover.certified` for every finite label type with at least two elements. A single well-founded [protocol](Recover/Protocol.lean) returns the true table on every random branch. Its transcript certifies uniqueness and never queries the diagonal or repeats an unordered pair. The expected query bound is $\min(n^2,160000000000\sqrt{nks})$.
* [Lower.lean](Recover/Lower.lean) proves `Recover.lower_bound`. Unfold [Hard and Bounded](Recover/Hard.lean) to see the order of quantifiers. A single finite family on exactly $n$ labels works against every protocol in that same model. At precision strictly below $1/12$ and success probability at least $2/3$ on each input the expected cost on some member is at least $\min(n^2,\sqrt{nKS})/100000$ for $256 n\le K\le S\le n^2$ and $n\ge256$.

## Definitions and proof structure

[Optimum.lean](Recover/Optimum.lean) defines `edges` and `size` by minima over the naturals. A certificate stores ordered pairs. Symmetry means that one orientation suffices and loops can be discarded. [Force.lean](Recover/Force.lean) proves Proposition 2.2 in the form of a criterion for an arbitrary certificate. [Model.lean](Recover/Model.lean) defines the graph distance using positive edge lengths and trails. Isolated slots, loops and parallel edges are harmless. [ModelGraph.lean](Recover/ModelGraph.lean) embeds an ordinary connected realization into this convention.

1. [Geo.lean](Recover/Geo.lean) checks bounds in order using bounded lists of known neighbors. The proof of a fitting list is by maximality. [WeightModels.lean](Recover/WeightModels.lean) controls the joint weight of the linear models for hidden graphs.
2. [Game.lean](Recover/Game.lean) gives composition rules for input-dependent expected costs. [Trial.lean](Recover/Trial.lean) combines learning with verification. [Hidden.lean](Recover/Hidden.lean) pays for both kinds of interruptions. [Outer.lean](Recover/Outer.lean) proves the adaptive bound after both restart rules. The transition from plans to actual query trees treats every real answer separately, including impossible transcripts.
3. [ScaleParam.lean](Recover/ScaleParam.lean) selects the family. [Host.lean](Recover/Host.lean) realizes the padded metrics within the edge budget. [ScaleCert.lean](Recover/ScaleCert.lean) certifies the same tables. [Tape.lean](Recover/Tape.lean) preserves expected queries and the output distribution on a finite family. [LowerProbe.lean](Recover/LowerProbe.lean) couples neighboring inputs.

The Lean tree uses real arithmetic, classical choice and finite random choices at each node. The computational model counts queries. No efficient implementation follows from the Lean code. The high-probability corollary, the extension to arbitrary tapes and Corollary 6.5 are written arguments.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. From the repository root follow [the setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 029 --lean /path/to/lean`. This compiles the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
