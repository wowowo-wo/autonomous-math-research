# ComponentCosts

[Paper 020](../../../preprints/020-component-costs/paper.pdf) · [Theorem index](../../CONTENTS.md) · [Build log](lean-check.log)

This package uses Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). After [preparing the package](../../../REPRODUCING.md#mathlib), run the following from the repository root.

```sh
python3 verify.py 020 --lean "$(command -v lean)"
```

The verifier checks the manifest, runs the independent Python tests, builds all 87 modules from source, checks the axioms of 156 declarations and runs Lean's kernel checker on every module. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [root module](ComponentCosts/Main.lean) imports the full development.

## Reading the statements

Begin in `ComponentCosts.Observations`. An [Input 1](ComponentCosts/Input.lean) gives a metric on a finite set, finitely many observed nonempty ranges and a singleton observation for every point. The parameter 1 in the input fixes a single layer of points. It is independent of the copy count `d`. The scale factor is `μ` and `hμ` is the proof of its lower bound. The functions `P.cost hμ K d` and `P.rate hμ K` denote the optimum at a given width and the limiting cost per copy. The comparison inequalities are cross-multiplied, with both widths positive.

| Paper | Lean files and scope |
| --- | --- |
| Proposition 2.3 | [FreeComponents](ComponentCosts/FreeComponents.lean) identifies component maps. [Components](ComponentCosts/Components.lean) and [Presentation](ComponentCosts/Presentation.lean) pass between presentations and relation budgets. |
| Section 3 | [ClosedLevels](ComponentCosts/ClosedLevels.lean) and [LocalGrades](ComponentCosts/LocalGrades.lean) give field-independent costs. [BallCost](ComponentCosts/BallCost.lean) treats observations by balls of an ultrametric. [ClosedBalls](ComponentCosts/ClosedBalls.lean) treats ranges including every ball and closed under nonempty intersections. |
| Sections 4–5 | [Triple](ComponentCosts/Triple.lean) and [Retime](ComponentCosts/Retime.lean) transfer directed fitting rank to ultrametric inputs. [Amplify](ComponentCosts/Amplify.lean), [Transfer](ComponentCosts/Transfer.lean) and [Polynomial](ComponentCosts/Polynomial.lean) encode integer polynomial systems. |
| Theorems 1.1–1.2 | [LocalDichotomy](ComponentCosts/LocalDichotomy.lean) gives the criterion and exact two costs under the optional locality bound. [UniversalComparison](ComponentCosts/UniversalComparison.lean) tests rigidity over two fields at any positive width. |
| Theorem 1.3 and Section 6 | [RatesMetric](ComponentCosts/RatesMetric.lean) proves convergence. [RationalBudget](ComponentCosts/RationalBudget.lean) encodes a rational bound. [CommonRate](ComponentCosts/CommonRate.lean) and [UniversalComparison](ComponentCosts/UniversalComparison.lean) characterize attainment at a field-independent limit. [Commutator](ComponentCosts/Commutator.lean) includes the case of a single commutator equal to the identity. |
| Theorem 1.4 at fixed widths | [Comparison](ComponentCosts/Comparison.lean) and [UniversalComparison](ComponentCosts/UniversalComparison.lean) give the criteria for all inputs. [TestSystems](ComponentCosts/TestSystems.lean) defines matrix and scalar solvability using finite families of pairs of expressions. [Corner](ComponentCosts/Corner.lean) recovers the scalar test with matrix units. |
| Corollary 7.1 | [TablesUltra](ComponentCosts/TablesUltra.lean) and [TransferUltra](ComponentCosts/TransferUltra.lean) pass to an ultrapower. [Width](ComponentCosts/Width.lean) tests divisibility via a prescribed additive monoid. [GermMatrix](ComponentCosts/GermMatrix.lean), [CornerRep](ComponentCosts/CornerRep.lean) and [Embedding](ComponentCosts/Embedding.lean) give the representation of the source field and the converse. |

The formal criterion uses a unital ring homomorphism. Injectivity is automatic for a field mapping into a nonzero ring. The finite-field arithmetic illustration, the translation into existential sentences and the limiting comparison by characteristic are written arguments. Neither the correspondence with the text nor the novelty of the results has been certified by a human reviewer.
