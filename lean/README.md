# Lean formalizations

Use Lean 4.36.0 for 001–002 and 006–015. Use the separate Lean 4.33.1 and Mathlib projects for 003–005 as explained in the [guide](../REPRODUCING.md). The [theorem catalogue](CONTENTS.md) links declarations, manuscripts and build logs.

Run `lake build Patrol` or another standard library target from this directory. The two Lean 4.36.0 Mathlib targets, `GridTriangles` and `Minesweeper`, each use a separate Lake project in their own directory under `AutonomousMath/`. Follow the [Mathlib instructions](../REPRODUCING.md#mathlib) before using them.

The [repository verifier](../REPRODUCING.md) checks hashes, runs the Python tests, recompiles in temporary directories and checks the axiom reports. For the intended trust assumptions, see [AI disclosure](../AI_DISCLOSURE.md).
