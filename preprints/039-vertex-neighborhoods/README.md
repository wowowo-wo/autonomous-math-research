# Counting Graphs from Lists of Vertex Neighborhoods

Ryo Fukano · 039 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/DeckOne/) · [Finite checks](../../computational/039-vertex-neighborhoods/) · [日本語](../../research_notes/039-vertex-neighborhoods/)

## How many graphs have the same local views?

A card shows a vertex, its neighbors and all edges among them. It marks the vertex and omits the names. We ask how many pairwise nonisomorphic connected graphs on $n$ vertices of maximum degree at most $d$ can have the same multiset of cards. In a second version each card need only belong to one common list of at most $n$ types.

Let $M$ be the largest family size in either version. Put $m=\lfloor n/2\rfloor$, $k=\min(d-2,\lfloor m/2\rfloor)$ and let $H_2$ denote binary entropy in bits. Uniformly for $3\le d\le n$,

$$
\log_2 M=(1+o(1))m^2 H_2(k/m).
$$

Without a degree bound the leading term is $n^2/4$. For a fixed list there is a further loss in the exponent if every graph in the family requires many edge deletions to become bipartite.

[Preprint 038](../038-rooted-ball-counts/) varies the observation radius. Here the radius is one and the degree bound can grow arbitrarily with the graph. The key step uses local positions. When two edges share a vertex, their positions in the card at that vertex determine whether the third edge of the triangle is present.

## Verification

The [formal scope](../../lean/AutonomousMath/DeckOne/) describes the count and the stability estimate. The [decoder test](../../computational/039-vertex-neighborhoods/) exercises both positive and negative inferences on 34,576 inputs.

OpenAI Codex conducted the research and prepared the paper, Lean proofs and tests under the author's direction. No human has verified the proofs or their correspondence to the paper. This preprint has not been peer reviewed. The literature search does not establish priority.
