# Planar fitting from pairwise readings

[Paper](../../../preprints/025-planar-fitting/) · [Theorem index](../../CONTENTS.md) · [Kernel log](lean-check.log) · [Algorithm and tests](../../../computational/025-planar-fitting/)

After [setting up Mathlib](../../../REPRODUCING.md#mathlib), run `python3 verify.py 025 --lean /path/to/lean` at the repository root with Lean 4.36.0.

## Main statement

[Rational](PlaneFit/Rational.lean) proves `rational_fitting` for every finite nonempty set of labels and every complete rational table with the symmetry, nonnegativity and diagonal conditions in [Geometry](PlaneFit/Geometry.lean). It proves existence of a result and compares every result to every competing real placement. In particular a competitor with zero error forces zero error. The coordinates are real in the proof.

* [Algorithm](PlaneFit/Algorithm.lean) covers the zero table, the exact case and doubling. [Gap](PlaneFit/Gap.lean) proves the exact criterion and a positive lower bound after failure. [Denominator](PlaneFit/Denominator.lean) handles rational inputs.
* [Select](PlaneFit/Select.lean) uses a sufficient condition for a trial to succeed independently of sign and rounding choices. An earlier failure rules out this condition. The relation allows more outputs than a fixed deterministic tie-breaking rule. No monotonicity of the outcomes is required.
* [Fit](PlaneFit/Fit.lean) proves soundness of every accepted trial and feasibility under the promise of a fit. The trial uses the [projection](PlaneFit/Projection.lean) on a longest pair and [relative signs](PlaneFit/Signs.lean) from quadruples.
* [Cycle](PlaneFit/Cycle.lean) proves the closed walk estimate by induction using [Parts](PlaneFit/Parts.lean). [Heights](PlaneFit/Heights.lean) uses [potentials](PlaneFit/Potentials.lean) and the closed walk estimate to obtain simultaneous height constraints.

The proof formalizes the certificate and its guarantee. The production of certificates by graph search, rounded square roots and a shortest-path algorithm, the representation of exact coordinates and the bit complexity are justified in the paper. The executable Python code is independent of Lean.
