# Local Neighborhoods Determine Planar Graphs up to Small Edit Distance

Version 0.1.0 · [10.5281/zenodo.25698285](https://doi.org/10.5281/zenodo.25698285)

All versions · [10.5281/zenodo.25698284](https://doi.org/10.5281/zenodo.25698284)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Japanese notes](../../research_notes/004-planar/) · [Checks](../../computational/004-planar/check.py)

Ryo Fukano · Prove2Me account [ryo](https://prove2.me/submissions/865b0abb-7064-4e1c-a5fe-a1486c1f7bba) · Result 004

For every $\varepsilon>0$ there exists a radius $r$ such that two simple planar graphs on $n\ge 1$ vertices with identical multisets of rooted radius-$r$ balls differ by at most $\varepsilon n$ edge edits after relabeling. The radius is independent of the maximum degree. The [formal target](../../lean/AutonomousMath/PlanarLocal/Definitions/Def_TCS500_D_Graphs.lean) requires exact agreement of the multisets.

The main file applies Reduction to Prediction. Prediction uses PrivateLoss and PublicRound, which in turn uses Sixth. The opening of the archived explanation describes Prediction as pending when the main proof was submitted. All five supporting proofs were subsequently available by the time the main result was accepted. See the [six source files and acceptance records](../../lean/AutonomousMath/PlanarLocal/records.json). This record concerns the [Atlas target](https://vaclavrozhon.github.io/atlas/index.html#TCS-4376). It leaves priority for more general excluded-minor results open.

[Formal problem](https://prove2.me/theorems/eb6ca652-925d-5dea-8239-14d4aad4f01d) · [Accepted submission](https://prove2.me/submissions/865b0abb-7064-4e1c-a5fe-a1486c1f7bba) · [Lean source](../../lean/AutonomousMath/PlanarLocal/Submitted/Planar.lean) · [Submitted explanation](explanation.md) · [Citation](CITATION.cff)

Prove2Me recorded submission at 2026-12-25T20:04:47.417743+00:00 and acceptance at 2026-12-25T20:40:57.250299+00:00 (UTC). The [archive](../../lean/AutonomousMath/PlanarLocal/) gives hashes, dependencies and reproduction instructions. See the [AI disclosure](../../AI_DISCLOSURE.md).
