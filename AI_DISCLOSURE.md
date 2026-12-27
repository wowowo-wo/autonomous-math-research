# AI assistance and verification

OpenAI Codex assisted with problem selection, mathematical exploration, proof development, Lean formalization, Python tests and manuscript preparation. Ryo Fukano is the credited author.

Lean 4.36.0 checked the formal proofs. No human has verified the results or checked that the formal definitions, hypotheses and conclusions match the questions in the cited papers. The collection makes no claim of priority or external peer review.

Two points matter when interpreting the proofs. The Lights Out counterexample relies on compiled computations for two finite boards. The spider theorem bounds the cost recorded by the formal algorithm. The [word RAM analysis](lean/AutonomousMath/SpiderCooling/CLOCK.md) is a separate written argument.

The [verification guide](REPRODUCING.md) explains how to rebuild the proofs and run the independent Python checks. The Python programs themselves have not been formally verified.
