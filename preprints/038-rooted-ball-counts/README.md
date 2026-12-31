# Counting Graphs with Prescribed Rooted Balls

Ryo Fukano · 038 · 0.1.0-rc1 · GitHub preprint

[Paper](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Citation](CITATION.cff) · [Lean](../../lean/AutonomousMath/RootedBallCounts/) · [Finite checks](../../computational/038-rooted-ball-counts/) · [日本語](../../research_notes/038-rooted-ball-counts/)

## How many graphs fit one observation?

At each vertex of a finite simple graph, record the induced graph on its closed radius-$R$ ball with the vertex marked. Forget the vertex names and keep the multiset of rooted isomorphism types. One such multiset can describe at least 1,944 different trees on 176 vertices when $R=2$. The [finite check](../../computational/038-rooted-ball-counts/check.py) constructs them.

For a fixed integer $\Delta\ge 3$, let $F_\Delta(n,R)$ be the largest number of pairwise nonisomorphic connected graphs of order $n$ and maximum degree at most $\Delta$ that give the same observation. Write $q=n/R$. For all sufficiently large $n$ and $1\le R\le c_\Delta n$,

$$
\log F_\Delta(n,R)=\Theta_\Delta\left(\min\{n\log n,\ q(\log n+\log^2(2q))\}\right).
$$

The paper obtains the same order for connected $\Delta$-regular graphs when $n\Delta$ is even. The upper bound uses a list of at most $n$ allowed types and needs no multiplicities.

## When are there only polynomially many candidates?

Let $1\le R(n)\le n$. A uniform polynomial bound on the number of connected realizations holds exactly when $R(n)=\Omega(n)$. There is no degree restriction here. The same criterion holds for trees of maximum degree three. The paper also studies the time needed to output one representative of each isomorphism class.

## Verification

Lean proves the two-sided estimates for both degree classes, the polynomial threshold and a reduction from graph isomorphism. The [formal scope](../../lean/AutonomousMath/RootedBallCounts/) describes the additional results and the inputs used for graphs excluding a fixed minor. The running-time analysis is in the paper.

OpenAI Codex conducted the research, wrote the paper and produced the proofs and checks under the author's direction. No human has verified the proofs or their correspondence to the paper. This preprint has not been peer reviewed. The literature search does not establish priority.
