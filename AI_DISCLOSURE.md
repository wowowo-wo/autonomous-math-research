# AI assistance and verification

OpenAI Codex assisted with problem selection, mathematical exploration, proof development, Lean formalization, Python tests and manuscript preparation. Ryo Fukano is the credited author.

Lean 4.36.0 checked 001–002 and 006–015. Prove2Me accepted 003–005 with Lean 4.33.1. No human has verified the results.

For 001–002, two details affect the interpretation. The Lights Out counterexample relies on compiled computations for two finite boards. The spider theorem bounds the cost recorded by the formal algorithm. The [word RAM analysis](lean/AutonomousMath/SpiderCooling/CLOCK.md) is a separate written argument.

For 003, the bound counts transitions, and exhaustive search may be expensive. The proof in 004 uses a different intermediate partition procedure from the formal submissions. For 005, only the explicit example is formalized. The family and perturbation corollary have a separate geometric proof.

The [verification guide](REPRODUCING.md) explains how to rebuild the proofs and run the independent Python checks. The Python programs themselves have not been formally verified.

## Preprints 006–015

Ryo Fukano directed the project and is the named author. OpenAI Codex conducted the searches, devised arguments, wrote the formalizations and tests, and prepared the papers. The literature searches do not establish novelty. These preprints are available for review on GitHub with no DOI.

The [theorem catalogue](lean/CONTENTS.md) gives the exact declarations. For 006, 009, 010, 011, 012 and 013, specific finite computations use `native_decide` and depend on Lean's compiler and runtime. Other parts of the same articles can have smaller trust requirements. Consult each build log. The geometric interpretation in 011 and the passage from diagrams to ordered tracks in 012 include arguments in prose.
