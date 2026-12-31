# Entropy and Bounded Cutoff Windows for Nonbacktracking Walks on Ramanujan Graphs

Ryo Fukano · 044 · 0.1.0-rc1 · GitHub preprint

[PDF](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Lean proofs](../../lean/AutonomousMath/Entropic/) · [Finite checks](../../computational/044-nonbacktracking-windows/) · [日本語](../../research_notes/044-nonbacktracking-windows/) · [Citation](CITATION.cff) · [File hashes](SHA256SUMS)

## Does counting paths predict the mixing time?

Start on a uniformly chosen member of a set of $k$ directed edges. At each step there are $d-1$ ways to continue without reversing. Counting paths alone cannot rule out many paths ending on the same edge. For a connected nonbipartite Ramanujan graph of degree $d\ge3$ on $N$ vertices, we show that the walk mixes within a bounded number of steps of $\log_{d-1}(dN/k)$. The bound depends only on degree and accuracy. It works for every starting set, with no lower bound on the girth.

The proof bounds the loss in Shannon entropy at endpoints. For a general initial law we compare the entire total variation curve with the mass of the edges whose initial probabilities exceed a threshold. This comparison allows a spectral excess over the Ramanujan bound, at a cost in the time shift.

## Verification

[Lean](../../lean/AutonomousMath/Entropic/) checks the finite entropy inequality, the bounded window for all starting sets, and both sides of the comparison for general laws. It derives the required estimates from adjacency eigenvalue bounds on the mean-zero subspace and treats both strict logarithmic information tails. The asymptotic cutoff statement is a paper argument. [Python checks](../../computational/044-nonbacktracking-windows/) include exact counts for all nonempty directed starting sets on the tetrahedron and numerical tests of entropy inequalities.

OpenAI Codex developed the proofs, manuscript, Lean code and checks under human direction. Human verification, peer review and priority are unconfirmed.
