# Testing Symmetric Markov Chains from One Trajectory with O(n/ε) Transitions

Version 0.1.0 · [10.5281/zenodo.25698267](https://doi.org/10.5281/zenodo.25698267)

All versions · [10.5281/zenodo.25698266](https://doi.org/10.5281/zenodo.25698266)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Japanese notes](../../research_notes/003-markov/) · [Checks](../../computational/003-markov/check.py)

Ryo Fukano · Prove2Me account [ryo](https://prove2.me/submissions/e50793b9-733c-4ebc-9ffb-9bee9748f5d2) · Result 003

For an arbitrary starting state, a single trajectory of $O(n/\varepsilon)$ transitions suffices to distinguish $P=Q$ from discrepancy greater than $\varepsilon$ with error at most $1/3$. The [formal target](../../lean/AutonomousMath/MarkovTest/Definitions/Def_TCS500_D_Analysis.lean) assumes symmetric chains on $n\ge 2$ states and rational $0<\varepsilon\le 1/4$. The program searches finite decision tables exhaustively. The bound counts observations and gives no polynomial running time guarantee.

[Daskalakis, Dikkala and Gravin (2018), §6](https://proceedings.mlr.press/v75/daskalakis18a.html) posed the sample complexity question. In [Testing symmetric Markov chains with repeated blocks](https://vaclavrozhon.github.io/assets/documents/markov-blocks.pdf#page=8), dated 27 December 2026, Václav Rozhoň credits the earlier Lean proof by ryo in the abstract and §6. Reference [5] links directly to the submission below. The efficient implementation in that paper is a separate contribution.

[Formal problem](https://prove2.me/theorems/1541a961-33aa-5caa-a212-2ad9121fa14d) · [Accepted submission](https://prove2.me/submissions/e50793b9-733c-4ebc-9ffb-9bee9748f5d2) · [Lean source](../../lean/AutonomousMath/MarkovTest/Submitted/Markov.lean) · [Submitted explanation](explanation.md) · [Citation](CITATION.cff)

Prove2Me recorded submission at 2026-12-25T21:12:23.200026+00:00 and acceptance at 2026-12-25T21:13:58.657822+00:00 (UTC). The [archive](../../lean/AutonomousMath/MarkovTest/) gives hashes, dependencies and reproduction instructions. See the [AI disclosure](../../AI_DISCLOSURE.md).
