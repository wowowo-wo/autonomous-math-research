# Rigidity and Universality for Approximation Costs of Component Persistence Modules

Ryo Fukano · [ORCID](https://orcid.org/0009-0001-8331-128X) · 020 · 0.1.0-rc1

[Paper](paper.pdf) · [TeX](paper.tex) · [Bibliography](references.bib) · [日本語解説](../../research_notes/020-component-costs/)

Consider the connected components of a finite metric space at each distance threshold, observed on selected subsets including every singleton. We count the relations in a shortest presentation of any module that approximates those data up to a multiplicative change of scale $\mu\ge 1$. We allow extra generators and arbitrary linear combinations across $d$ copies over a field $K$.

## The distance criterion

Put $q=\mu^2$. If the allowed positive distances contain no triple

$$0<a<b<c,\qquad b\le qa<c\le qb,$$

then every input has cost $nd$ for an integer $n$ independent of $K$ and $d$. When such a triple exists, an ultrametric on those three distances can encode any finite system of integer polynomial equations in noncommuting variables. The cost is $nd$ if the system has a solution in $d$ by $d$ matrices over $K$, and $nd+1$ otherwise. The paper gives the precise additional inequality when the observations must be local.

## Comparison and verification

Theorems 1.1–1.3 give the distance criterion, realization and the classification of attainment at a common limiting cost. Theorem 1.4 compares the cost per copy over two fields. Corollary 7.1 gives the exact representation dimension governing an inequality on all inputs. See [the Lean statements](../../lean/CONTENTS.md) and [proof guide](../../lean/AutonomousMath/ComponentCosts/).

Lean verifies the criteria at prescribed sizes using polynomial solvability and unital ring maps. The translation into existential sentences, finite-field arithmetic example and limiting comparison by characteristic have written proofs. The paper credits prior work on exact persistence presentations and directed index coding.

[Kernel replay and axiom reports](../../lean/AutonomousMath/ComponentCosts/lean-check.log) · [Independent finite checks](../../computational/020-component-costs/)

OpenAI Codex conducted the research, wrote the manuscript and prepared the proofs and checks under Ryo Fukano's direction. Human verification and peer review are pending. Formal verification does not establish priority or the fidelity of the formal statements to the manuscript. See the [disclosure](../../AI_DISCLOSURE.md).

Cite [this version](CITATION.cff) together with its Git revision. This GitHub preprint has no DOI. The [manifest](SHA256SUMS) covers the paper, proofs, checks and notes.
