# Signed Word Equations and Attainment of Fractional Graph Ranks at Four

[Research note 018](../../../preprints/018-rank-four/) · Lean 4.36.0 · Mathlib v4.36.0

## Reading the statements

The formal relation is the complement of the side-information graph $G$, with no diagonal. It lists the required zero blocks in a [fitting matrix](RankFour/Minrank.lean) and the pairs that must be orthogonal in a [projective representation](RankFour/ProjectiveLower.lean).

1. [FixedGraph](RankFour/FixedGraph.lean) proves all minima in Theorem 1.1 on the same 274 vertices. A conflict clique is an independent set in $G$. A fit at $d=2$ of rank nine rules out five independent vertices. [TenSimultaneous](RankFour/TenSimultaneous.lean) includes the infima. A fixed field of characteristic two is excluded from the equality, but is included when minimizing over fields.
2. [SimultaneousRank](RankFour/SimultaneousRank.lean) realizes signed word equations in the algebraic and orthogonal models. [CommonSigns](RankFour/CommonSigns.lean) relates existence in one model to a common attaining size.
3. [Collections](RankFour/Collections.lean) represents each model by its exact feasibility predicate. Taking intersections and adjoining zero gives an additive monoid closed under odd binomial coefficients. [OrbitClass](RankFour/OrbitClass.lean) and `universal_collection` give a uniform converse for every nonempty collection. The tail theorem covers arbitrary collections with a common positive size. The maximum formula for a finite family is stated in terms of the individual eventual divisibility tests.
4. [VisibleProfile](RankFour/VisibleProfile.lean) transfers the finite quotient condition. [WireProfile](RankFour/WireProfile.lean) gives a degree-five construction via cycles. The proof does not certify the effectiveness of the undecidability reduction, the size estimate, the geometric restrictions in the paper or the infinite-family maximum formula.

The [six-to-twenty implication](RankFour/Collections.lean) uses the third exterior power. Compare the [counterexample for general conflict graphs](../Multicoloring/Multicoloring/Six.lean).

## Rebuild

From this directory with the pinned toolchain on PATH, run

```sh
lake exe cache get
lake build RankFour
python3 verify.py "$(command -v lean)"
```

Import `RankFour.Main` for the entire library. The [verifier](verify.py) compiles the sources in an empty directory, audits the selected declarations and replays each module in its own Lean kernel process. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. Set `PROOF_JOBS=1` to run serially. See the [log](lean-check.log) and [repository instructions](../../../REPRODUCING.md#mathlib) for sharing a Mathlib cache and checking the file hashes.
