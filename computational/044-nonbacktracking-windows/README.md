# Finite endpoint checks

Run in this directory with Python 3.11 or later. Only the standard library is used.

```sh
python3 -B test_entropy.py
python3 -B -O test_entropy.py
```

The tests use explicit exceptions and unittest methods. Optimization leaves them active. All laws, supports, recurrence and flow identities, conditioning mixtures and mass checks use integers and fractions. Logarithms, square roots and expressions depending on them use 60-digit Decimal arithmetic. For these comparisons the allowed error is 10⁻⁴² times the largest of 1 and the two absolute values. This tolerance is a numerical check, without interval certification.

## Walks and indexing

The fixtures are the complete graphs on four and five vertices, the complete bipartite graph with sides of size three, the cube and a 40-cycle with opposite vertices joined. The examples include bipartite, nonbipartite and triangle-rich walks. Vertex starts are uniform on one, two, three or all vertices, plus a weighted law with masses 2/3 and 1/3 and k=3. For radii j=0 through 5 the oracle extends every legal prefix with no immediate reversal and aggregates paths of length j+1 by last edge and head. These are compared with the incoming-edge update and its marginal. The outgoing marginal of edge index j equals K_j. Vertex starts have d first choices and q=d−1 subsequent choices.

The separate directed tests use one edge, all edges entering a fixed vertex, and a three-edge set. After a prescribed incoming edge there are only q first choices. For j≥1 the unrestricted last-edge distribution from the head law is exactly q/d times the constrained law plus 1/d times the law after a forced reversal followed by j−1 legal steps. The tests check this mixture, marginal domination, and the entropy cost of conditioning. No vertex-start recurrence is assumed for an arbitrary fixed incoming edge.

## Finite estimate

Write Q for neighbor averaging. Starting with D₀=2α and V₀=0, the tests advance Dᵢ₊₁=(2d Kᵢ₊₁+Dᵢ)/q and Vᵢ₊₁=Vᵢ+Dᵢ. They check the first step, three-term recurrence, support and atom bounds, both flow identities, the mass identity with its boundary term, the error bound 20 and the squared root-mass bound 10000 k qʲ. For f=Vⱼ+Kⱼ, zero values use log 0=0 only in the totalized expressions. The test checks that f(x)=0 forces Vⱼ(y)=0 at every neighbor, including examples with f(y)>0 and f(y)=0.

Set c=(log q)/2, A=1+c(q+1)/(q−1), κ=(A(q+1)−c(q−1))/(2√q), r=2√q/d and v=(q−1)/(2d). Scalar cases include ratios q and 1/q where the support inequality is tight. The walk checks cover the corrected edge inequality, the factor four in the Dirichlet identity, the sink estimate, the aggregate bound and Jensen's inequality.

The explicit endpoint check uses S=sum f, M=(sum √f)²/N, λ an upper bound on the nonconstant spectrum of Q, and δ=max(0,λ−r). It tests

    H(Kⱼ) ≥ log k + j log q − κ j δ/v − E
    E = 8(A+1) + log(k〈α,f〉) + κ(1−λ)M
        + (v log q − κδ)(j/v − S).

This follows by applying 〈√f,Q√f〉 ≤ λS+(1−λ)M in the aggregate estimate. The residual is evaluated on each example. It may be large and the lower bound may be negative. It remains a finite check outside k qʲ ≤ N. It does not establish a uniform asymptotic bound on E, prove cutoff or verify Lean code.

The spectral inputs come from the elementary spectra of the fixtures. For complete graphs use −1/(N−1), for the complete bipartite graph use 0 and for the cube use 1/3 (coordinate sign characters). For the last graph Fourier modes t have eigenvalues (2 cos(πt/20)+(−1)ᵗ)/3. Odd modes give at most 1/3 and nonconstant even modes at most (2 cos(π/10)+1)/3 < 97/100. This example exercises positive δ. The tests check the quadratic form only on the generated vectors. Enumeration grows exponentially with radius and is intended for small fixed examples.

## Directed-edge windows

Run the independent directed-edge checks in this directory with either command.

```sh
python3 -B test_window.py
python3 -B -O test_window.py
```

The start is uniform on a nonempty **set of directed edges**. The test covers all 4,095 such sets on K₄, including the 3,302 with k > N, where N is the number of vertices. It also tests every cardinality on K₅, the Petersen graph, K₃,₃ and the cube using prefixes in tail and head order plus two other selections. Both orientations are present in Ω. The full set is tested on every graph.

Starting from one count per selected edge, send each count to all q=d−1 legal successors. Every edge has q predecessors and q successors. At time t the total is k qᵗ. The tests use integers and fractions for mass, the atom cap, support, total variation and scale comparisons. KL divergence to uniform uses 60-digit Decimal logarithms with absolute tolerance 10⁻⁴² and omits zero counts. A cache keyed by sorted counts is used only for permutation-invariant statistics. Propagation uses the labeled counts.

For every start the test considers **all** nonnegative j with k qʲ ≤ dN ≤ k qʲ⁺¹. This includes both adjacent integers at an exact positive power. It checks times from zero through max(j)+5. The suite checks the TV lower bound 1−k qᵗ/(dN), monotonicity of TV and KL, initial KL log(dN/k), and stationarity for k=dN. For k>N it checks the AllKL bound log d even at time zero. Once dN ≤ k qᵗ⁺¹, the k≤N case also checks the intermediate vertex-scale index m≤t with k qᵐ ≤ N ≤ k qᵐ⁺¹.

The finite examples satisfy the sampled KL envelope log(2d) once dN ≤ k qᵗ⁺¹. With ε=1/3 and b=3 the tests check TV ≥ 1−ε when t+b≤j and TV ≤ ε when t≥j+b on the graphs satisfying the absolute spectral hypothesis. K₄ and K₅ have nonconstant normalized eigenvalue −1/(N−1). The Petersen graph has nonconstant normalized eigenvalues 1/3 and −2/3. The bipartite examples have upper nonconstant eigenvalues 0 and 1/3 respectively, so they fit the upper spectral hypothesis for KL. Their eigenvalue −1 excludes them from the late TV assertion. For singleton starts the test checks TV ≥ 1/2 throughout on these two examples because the head alternates sides.

These constants are finite regression thresholds. The checks do not extract Lean witnesses for D or b, prove uniform bounds over regular graphs, or compute spectra numerically.

## Nonuniform starts and information tails

Run the independent rational checks with either command.

```sh
python3 -B test_tails.py
python3 -B -O test_tails.py
```

The oracle counts legal continuations from each directed edge. A row at time t has total qᵗ. Dividing by that total and weighting by the initial law gives the terminal distribution. All comparisons use integers and fractions. The fixtures include a point mass, uniform measure, sparse and full-support nonuniform measures, repeated masses, unequal weights and zeros.

For K₄ and times 0 through 8, the transfer test computes the worst TV distance among all uniform k-edge starts for every k by enumerating all 4,095 nonempty sets. It checks that descendants of atoms strictly larger than u carry at least the heavy mass and occupy at most qᵗ times the number of such atoms. For positive u it tests the LowerTail bound with error qᵗ/(|Ω|u). The upper test includes u=0 and thresholds equal to atom sizes. It takes ε to be the maximum of the worst uniform-set TV, 1/16 and ku (omitting ku for k=1), skipping values above 1/2. This enforces the hypotheses in UpperTail independently of the law under test. With retained mass z>ε the test normalizes the retained atoms and computes the maximizing TV event. It checks the signed inequality at each score relative to the kth largest, and compares the resulting event gain with the exhaustive maximum. Equality z=ε takes the small-mass branch. For k=|Ω| the constraint ku≤ε forces z≤ε.

The second test checks both information-tail inequalities in §5 on K₄ and K₅ at times 0 through 12 with ε in {1/2,1/3,1/4}. These graphs allow δ=0. Using the trial shift A=2/ε, the strict lower and upper events are evaluated at atom thresholds qᵗ/(|Ω|ε) and qᵗ/(|Ω|qᴬ), respectively. This avoids taking logs of zero or rounding ties. When z>ε the test also checks the paper's choice max(1,floor(z/u)), its counting-time inequality and the top-score bound for the retained law. The trial shift is only a finite regression value. The checks neither determine a universal constant nor exhaust the space of nonuniform laws.
