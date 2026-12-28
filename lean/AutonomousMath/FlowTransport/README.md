# Flow sparsification by finite metric transport

[Research note 016](../../../preprints/016-flow-transport/) · Lean 4.36.0 · Mathlib v4.36.0

Lean proves the existence, quality and size assertions of Theorem 1.1 and the finite transport result in Theorem 1.2. The deterministic running-time bound for rational inputs in Section 5 is not formalized.

## What the statements mean

* [FlowMain.lean](FlowMain.lean) proves `FlowLift.flow_sparsification` for finite undirected graphs, nonnegative real capacities, an injective terminal labeling, at least two terminals and $0<\varepsilon\le1$. It also proves `rational_sparsification`, which allows rational output capacities even for real input capacities, with a larger absolute constant. The second proof uses classical existence of rational approximants.
* [FlowAssemble.lean](FlowAssemble.lean) defines `Quality` using simple-path routings. It includes the two inclusions, with a factor of $(1+\varepsilon)^{-1}$ applied to demands in the reverse direction. The size exponent in [FlowMain.lean](FlowMain.lean) uses natural-number subtraction, so $m=\max\{\binom{k}{2}-k-1,0\}$. The expression $(1/\sqrt{\varepsilon})^m$ is $\varepsilon^{-m/2}$. [FlowSize.lean](FlowSize.lean) gives the absolute constant $20{,}736{,}000$.
* [FlowPath.lean](FlowPath.lean) records a path by its endpoints and its edge set. The inductive witness specifies the traversal and excludes vertex repetitions. A path may pass through other terminals. [FlowDual.lean](FlowDual.lean) defines `routes` and proves `routes_iff`. The two orientations of an unordered demand can be split arbitrarily across the two ordered coordinates. They share the same edge capacities. [FlowGreedy.lean](FlowGreedy.lean) combines opposite coordinates when counting dimensions.
* [FlowSimple.lean](FlowSimple.lean) eliminates loops and combines parallel edges without changing routability. Its theorem `simple_sparsification` produces exactly one edge slot per unordered vertex pair, allowing zero capacity.
* [FlowTransport.lean](FlowTransport.lean) proves the box theorem with prescribed point masses, finite support and simultaneous couplings for all centers. The support bound follows from `stateBound_power`. [FlowSmooth.lean](FlowSmooth.lean) uses a measurable nearest point to $F(z)$ in the finite state set, with $F(Q(z))$ as an error comparison. [FlowKR.lean](FlowKR.lean) converts the scalar inequalities to couplings.
* [FlowBound.lean](FlowBound.lean) proves the size and sufficiency of a separating test family. [FlowTrim.lean](FlowTrim.lean) and [FlowOpt.lean](FlowOpt.lean) give the trimming and optimization results. [FlowPacking.lean](FlowPacking.lean) and [FlowTriangles.lean](FlowTriangles.lean) prove the packing estimate and its dimension reduction.
* [FlowLift.lean](FlowLift.lean) pulls back a pseudometric using differences of expected distances. [FlowProduct.lean](FlowProduct.lean) constructs the product measures and couplings. [FlowConnect.lean](FlowConnect.lean) connects component representatives for test selection. [FlowTag.lean](FlowTag.lean) retains a component index so the output cannot route any new cross-component demand.

## Rational input

| File | Checked statement |
| --- | --- |
| [FlowVertex.lean](FlowVertex.lean) | A bounded test polytope can be checked on its vertices. The number of candidate bases is at most $(\lvert Q\rvert+d)^d$. Rational rows give rational vertices. |
| [FlowLP.lean](FlowLP.lean) | The metric LP has $n^2$ variables and $n^3+2n^2+n+1$ inequalities for $n$ input vertices. A violating optimizer produces a greedy step. |
| [FlowBits.lean](FlowBits.lean), [FlowBasic.lean](FlowBasic.lean) | Cramer's rule gives a bit bound at extreme points of a rational LP. A nonempty compact feasible region has an optimizer satisfying this bound, independently of the objective. |
| [FlowBudget.lean](FlowBudget.lean) | A rational violating demand has an optimizing response with polynomially bounded bit lengths. The bound uses the input dimensions and capacity sizes. |
| [FlowRational.lean](FlowRational.lean) | Dyadic scale enumeration, count and exponent bounds, rationality of the finite support. |
| [FlowProjection.lean](FlowProjection.lean), [FlowOptimum.lean](FlowOptimum.lean) | Rational transport weights and couplings for finite rational data, and rational LP attainment. |

The proof uses classical choices. It does not give an end-to-end deterministic program with a proved bound on bit operations. In particular, the finite LP reductions and bounds on basic solutions do not establish a polynomial-time LP solver, an implementation of the greedy search, or a uniform simulation of the complete construction.

## Reproduction

Use Lean 4.36.0 and the Mathlib revision pinned in [lake-manifest.json](lake-manifest.json). Run these commands in this directory.

```sh
lake exe cache get
python verify.py
```

Alternatively, set `RESEARCH_PACKAGES` to the existing `.lake/packages` directory of a compatible Mathlib build and run `python verify.py /path/to/lean`. The optional `FLOW_JOBS` variable controls the number of concurrent modules. The verifier builds in a new temporary directory, checks the module inventory and rejects warnings, missing reports and dependencies on axioms outside `propext`, `Classical.choice` and `Quot.sound`. See [lean-check.log](lean-check.log) for the recorded run.

Human review of the correspondence between the mathematical text and the formal statements is pending.
