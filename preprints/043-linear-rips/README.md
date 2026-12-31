# Linear-Size Filtrations for Vietoris–Rips Persistence in All Dimensions

Ryo Fukano · 043 · 0.1.0-rc1 · GitHub preprint

[PDF](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Lean proofs](../../lean/AutonomousMath/Rips/) · [Finite checks](../../computational/043-linear-rips/) · [日本語](../../research_notes/043-linear-rips/) · [Citation](CITATION.cff) · [File hashes](SHA256SUMS)

## How much of a filtration can one keep?

On $N$ points, the Vietoris–Rips complex eventually includes all $2^N-1$ nonempty simplices. One can keep at most $104N$ across all scales and dimensions if one allows a multiplicative change of scale of order $\sqrt{\log N}$. The same filtration works for intrinsic Čech persistence. The total includes the faces needed to make the maps inclusions.

For every fixed positive degree there are metrics where even a persistence module of pointwise dimension at most $CN$ needs a factor of this order, for each fixed $C>0$. Each example works over all fields. The construction detects independent classes by assigning integer labels to edges and evaluating products of cochains.

## Verification

The [Lean project](../../lean/AutonomousMath/Rips/) proves the total size bound, the inclusion comparison up to realized homotopy equivalence, and an explicit logarithmic obstruction to factoring cohomology restrictions. It also proves the [two upper interleavings](../../lean/AutonomousMath/Rips/Rips/Simultaneous.lean) for the small filtration and the [lower bound](../../lean/AutonomousMath/Rips/Rips/InterleavingBound.lean) from an arbitrary interleaving. These statements use ordered simplicial homology. The article interprets growth rates. The [finite checks](../../computational/043-linear-rips/) test tied scores, transitions and products of cycles.

OpenAI Codex developed the proofs, manuscript, Lean code and checks under human direction. Human verification, peer review and priority are unconfirmed.
