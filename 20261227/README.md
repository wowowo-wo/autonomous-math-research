# Autonomous Mathematical Research — December 27, 2026

**Ryo Fukano** · [ORCID](https://orcid.org/0009-0001-8331-128X) · Release candidate 0.1.0-rc1

**Formally verified in Lean 4.36.0. No human has verified the results or checked that the formal statements match the original questions.** See [AI assistance and review](AI_DISCLOSURE.md).

この回には、[正方形の Lights Out](lights-out/README.md) と [クモ型木の冷却数](spiders/README.md) の証明を収録しています。Lean で形式検証しましたが、結果や原問題との対応は人手で検証していません。

## Lights Out on a square grid

Which sets of buttons can you press without changing a single light in the end? On a $5\times5$ board there are exactly four, including the empty set. The same count holds for sides $17,53,161,\ldots$.

Write $d_n$ for the dimension of the space of such patterns over $\mathbb F_2$. The two results concern [Boyles’s Conjectures 5.1 and 5.2](https://arxiv.org/pdf/2202.09878#page=6).

* **An infinite family.** For every positive integer $k$, $d_{2\cdot3^k-1}=2$. The [proof of Conjecture 5.1](lights-out/Basis71.lean) gives two explicit patterns. Every solution is a unique sum of a subset of this pair.
* **A counterexample.** Conjecture 5.2 predicts $d_{a^k-1}=d_{a-1}$ for positive integers $k$ and odd positive integers $a$ with $21\nmid a$. Take $a=57$ and $k=2$. On side 56 only the empty pattern works. On side 3248 a nonempty pattern works too. This [disproves the equality](lights-out/Kernel71.lean) without computing the exact value of $d_{3248}$. A separate [Python calculation](lights-out/counter.py) gives 36.

## How long can a spider graph take to cool?

A spider consists of paths called arms that meet at a common center. Initially every vertex is warm. In each round, cooling spreads one edge from all cold vertices simultaneously. If any warm vertices remain, the player must choose one to cool. The goal is to delay completion as long as possible. A final round of spreading alone counts.

For arms of lengths 2, 5, 5 and 5, the maximum is eight rounds. For arbitrary positive lengths $L_1,\ldots,L_d$, the [algorithm](spiders/P65/PROOF.md) computes this maximum and decides whether it reaches a given threshold. The number of arms is part of the input.

The [Lean theorem](spiders/P65/formal/Input65.lean) bounds the cost of both computations by polynomials in the number of vertices $N=1+\sum_i L_i$ under a [specified cost model](spiders/P65/formal/CLOCK.md). This addresses the question in [Bonato et al., §7](https://arxiv.org/pdf/2606.12330#page=30) for an explicitly given tree. The bound does not imply polynomial time in the bit length of a compressed list of arm lengths.

## Reproduce the results

From the `20261227/` directory, run `python verify.py --quick` to check file integrity. For the Python tests and a fresh build of all 87 Lean modules, run `python verify.py --lean /path/to/lean`.

[Verification guide and trust assumptions](REPRODUCING.md) · [Citation](CITATION.cff) · [Licenses](../LICENSE.md)
