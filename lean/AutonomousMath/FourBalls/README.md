# Ball Intersections and Three-Dimensional Flats

[Paper 036](../../../preprints/036-four-balls/) · [Declarations](../../CONTENTS.md#036--ball-intersections-and-three-dimensional-flats) · [Replay log](lean-check.log)

## What the proofs cover

[Gap.lean](FourBalls/Gap.lean) compares the possible uniform enlargements for compatible radii and for equal radii. [Extract.lean](FourBalls/Extract.lean) produces four corners with a lower bound on the sum of the distances from every center. [GridLarge.lean](FourBalls/GridLarge.lean) constructs grids at arbitrarily large scales. [Jung.lean](FourBalls/Jung.lean) proves the two alternatives for the limiting radius ratio.

[Dichotomy.lean](FourBalls/Dichotomy.lean) proves the equivalence using the metric quotient of sequences in the cone. [ConeScale.lean](FourBalls/ConeScale.lean) allows the scale sequence to be fixed before choosing basepoints, independently of the free ultrafilter. [Retract.lean](FourBalls/Retract.lean) verifies the retraction bound and the ambient radius calculation for rectangular boxes. Optimality of the retraction constant and the graph application are outside this package.

## Reproduce

Use Lean 4.36.0 and the pinned Mathlib revision. Follow the [setup instructions](../../../REPRODUCING.md#mathlib) and run `python3 verify.py 036 --lean /path/to/lean` from the repository root. This rebuilds the modules, replays them and checks the public theorem dependencies. See [AI disclosure](../../../AI_DISCLOSURE.md).
