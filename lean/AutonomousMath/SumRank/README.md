# Tropical Rank of Entrywise Sums and Injective Hulls of Metric Products

[Paper 033](../../../preprints/033-tropical-rank/) · [Declarations](../../CONTENTS.md#033--tropical-rank-of-entrywise-sums-and-injective-hulls-of-metric-products) · [Replay log](lean-check.log)

## What the proofs cover

[Basic.lean](SumRank/Basic.lean) compares every nonidentity assignment with the diagonal. Rows and columns can be ordered independently. A strictly winning diagonal forces distinct rows and distinct columns by the exchange test. [LevelsMinor.lean](SumRank/LevelsMinor.lean) proves that restriction to any subset of matched pairs preserves a strict gap.

* Theorems 1.1 and 1.3 follow from [Addition.lean](SumRank/Addition.lean), [Extraction.lean](SumRank/Extraction.lean) and [TournamentSharp.lean](SumRank/TournamentSharp.lean). The upper bound excludes every sufficiently large order. The Ramsey argument is included.
* [Line.lean](SumRank/Line.lean) and [Product.lean](SumRank/Product.lean) give Theorem 1.2 at the level of the permutation criterion. The parameter in JL counts pairs, one more than the rank under test. The allowed loss equals twice the hyperbolicity parameter.
* [Threshold.lean](SumRank/Threshold.lean), [Finite.lean](SumRank/Finite.lean) and [Maximum.lean](SumRank/Maximum.lean) prove the sum and maximum formulas for the infimum. Empty sets of admissible errors correspond to infinity. [Nonattainment.lean](SumRank/Nonattainment.lean) realizes both endpoint behaviors.
* [Hull.lean](SumRank/Hull.lean) gives the equality at fixed order in the extremal function model. [Levels.lean](SumRank/Levels.lean) gives the exponential lower bound of Proposition 5.1 at the level of the JL tests.

The geometric interpretation of the permutation tests, the identification of extremal functions with the injective hull and the final rank-two example use arguments or sources in the paper. The separate order-32 computation uses Python.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 033 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
