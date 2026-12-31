# Exactness on Finite Subspaces and Large Scale Paracompactness

Ryo Fukano · 042 · 0.1.0-rc1 · GitHub preprint

[PDF](paper.pdf) · [TeX](paper.tex) · [References](references.bib) · [Lean proofs](../../lean/AutonomousMath/Exactness/) · [Finite checks](../../computational/042-finite-exactness/) · [日本語](../../research_notes/042-finite-exactness/) · [Citation](CITATION.cff) · [File hashes](SHA256SUMS)

## What is the cost of testing finite subspaces?

Fix a scale, a support radius $S$ and a total variation bound on probability rows at nearby points. Every finite subspace may choose its rows independently, using only its own points. Theorem 1.2 gives rows on the whole space at radius $2S$ with the same error. The converse also costs at most a factor of two in radius.

The forward factor is sharp. In the countable space of Proposition 2.2, every finite subspace works at scale one, radius one and zero error. At that scale no global radius below two works with any uniform error less than one.

## From pairs to whole balls

Two rows may be close in total variation even when the sum of the coordinate oscillations on a ball is large. Proposition 3.3 constructs new rows whose coordinate differences on each ball have one summable majorant of arbitrarily small total mass. The proof combines two scales using weighted medians.

Theorem 1.4 answers [Problems 4.7 and 5.1 of Cencelj, Dydak and Vavpetič](https://arxiv.org/abs/1208.2864v3). Exactness is equivalent to large scale paracompactness on any metric space. For barycentric partitions, where each row is uniform on its finite support, one may add the ball requirement while retaining uniform weights. This last conclusion assumes barycentric input.

## Verification

[Lean](../../lean/AutonomousMath/Exactness/) checks the support bounds and the probability estimates in the obstruction, the common oscillation estimates, and the equivalences for ordinary and barycentric partitions. Countability and diameter two are immediate from the example. The formalization also includes [the comparison with Yu’s finite sets](../../lean/AutonomousMath/Exactness/Exactness/Yu.lean). The manuscript explains the conventions used to compare with the cited questions. The independent [Python examples](../../computational/042-finite-exactness/) check finite cases with rational arithmetic. They do not establish the infinite obstruction. The paper has not been peer reviewed. The literature comparison does not establish priority.
