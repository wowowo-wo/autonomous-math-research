The Lean proof applies ryo4376.Reduction (shared local prediction implies the planar edit bound) to ryo4376.Prediction (existence of the shared rule). This submission is a conditional reduction. The shared rule remains a separate proof obligation on Prove2Me. The following explanation includes the mathematical argument for that obligation.

How well do local neighborhoods determine a planar graph up to isomorphism? The radius-$r$ ball at $v$ is the induced subgraph on vertices within distance $r$ of $v$, rooted at $v$. Its type is its rooted isomorphism class.

For every $\varepsilon>0$ there is an integer $r\ge1$ such that if two simple planar graphs $G$ and $H$ on $n\ge1$ vertices each have the same multiset of radius-$r$ ball types, then

$$
  \min_{\pi:V(G)\to V(H)\text{ bijective}}
  \left|E(G)\mathbin{\triangle}\pi^{-1}E(H)\right|
  \le \varepsilon n.
$$

After relabeling, at most $\varepsilon n$ edge insertions and deletions suffice to turn $G$ into $H$. The radius is independent of $n$ and the maximum degree. This is the planar case with exact agreement in Theorem 1.1 of *Local views and edit distance in graphs with an excluded minor*.

### Predicting component histograms

Two low-cost decompositions may yield very different components. We coordinate the deletions by predicting the number of vertices in components of each type.

Let $\mathcal T_n$ consist of the isomorphism types of connected simple graphs on at most $n$ vertices. For a spanning subgraph $L$ of $G$, let $h_L(i)$ count the vertices in components of type $i$. Given a public random seed $u$, the rule assigns a vector $K_u(G,v)\in\mathbb R^{\mathcal T_n}$ to each vertex $v$ using only its radius-$r$ ball type. The loss is

$$
 \mathcal L(G,L,u)=|E(G)\setminus E(L)|+
 \left\|h_L-\sum_{v\in V(G)}K_u(G,v)\right\|_1.
$$

By `shared_rule`, for every $\delta>0$ there is a radius $r$ such that for each $n$ a single rule and a finitely supported seed distribution work for all $n$-vertex planar graphs. Each such $G$ has spanning subgraphs $L_u$ with $\mathbb E_u\mathcal L(G,L_u,u)\le\delta n$.

To deduce the theorem, take $\gamma=\varepsilon/7$ and $\delta=\gamma/2$, and take $r$ from `shared_rule`. Some common seed gives combined loss at most $\gamma n$. The prediction sums agree by locality, so the triangle inequality gives $D+\|h_{L_G}-h_{L_H}\|_1 \le\gamma n$, where $D$ counts deletions in both graphs and $L_G,L_H$ are the resulting subgraphs.

Match as many components of each type as possible. If $m$ vertices remain unmatched on each side, the $\ell^1$ distance between histograms is $2m$. Extend the component isomorphisms by any bijection between the unmatched sets. Each set spans at most $3m$ edges by planarity. As in `planarLocal_of_commonComponents`, we use $D\le\gamma n$ and $m\le\gamma n$ separately to bound the edit cost by $D+6m\le7\gamma n=\varepsilon n$.

### Reducing the degree locally

To prove `shared_rule`, set $\eta=\delta/6$. We cannot simply bound component sizes. In an $n$-vertex star, reducing the center's component to $k$ vertices costs $n-k$ deletions.

A local procedure with public randomness groups vertices into disjoint, possibly disconnected bags. Each lies in a connected support of bounded diameter meeting boundedly many other supports. A bag $x$ has mass $\sum_{v\in x}(1+\deg_G v)$. In the quotient, the weight of a link counts surviving edges between its bags. The procedure groups bags with identical sets of heavier targets and deletes links of low weight relative to endpoint masses or with unresolved mass ratios.

The resulting quotient has degree bounded in terms of $\eta$ alone. The expected cost is at most $\eta n$ original edges (`public_tolerance`).

### Coordinating the cuts

Weighted separator bounds give a partition $P_\omega$ of the bags from independent uniform labels in an alphabet of size $a$. The expected weight of links crossing parts is at most $\eta n$. A fixed-radius quotient ball $B(x)$ contains the part $P_\omega(x)$ of $x$ and all labels needed to identify it. Write $\beta$ for a uniform bound on $|B(x)|$.

We use $P_\omega$ to define a distribution over colors for each bag. Initially bags are classified by size. At level $j$, the palette of $x$ consists of the classes in $B(x)$. A fixed rule selects a palette represented in $P_\omega(x)$, with law $p_x$. Equal parts give equal selections, so $d=d_{\rm TV}(p_x,p_y)\le\Pr[P_\omega(x)\ne P_\omega(y)]$.

For a common denominator $N_0$, let $A_x=\{(i,k):1\le k\le N_0p_x(i)\}$, where $i$ ranges over palettes and $k$ is an integer. Color $x$ by the palette of the first pair in $A_x$ in a public uniform random order. The first pair in $A_x\cup A_y$ lies in both sets with probability $(1-d)/(1+d)$. Thus colors differ with probability at most $2d$. Cutting links between colors costs at most $2\eta n$ in expectation.

We refine only monochromatic components of more than $K$ bags, using the same partition rule with private labels independent of the public seed. The expected cost is at most $\eta n$. Keep surviving edges within bags and along uncut links. Discarded vertices remain isolated. Let $Z_x$ count vertices of $x$ by component type. Averaging each vertex's type indicator over private labels gives the local prediction $K_u(G,v)$ in $G$ (`forecast_local`).

### Bounding the histogram error

At level $j+1$ we record the level-$j$ class and, for every public order, the set of possible values of $Z_x$. Let $f_j(x)$ denote the number of bags in the level-$j$ class of $x$. Set $P=a^\beta$, choose an integer $M$ with $P\beta\le\eta\sqrt M$, and put $K=M\beta^2$.

In a monochromatic component of more than $K$ bags, each $x$ has a center $z\in B(x)$ with the common palette. Since $x\in B(z)$, this palette contains every class in the component. There are more than $K/\beta$ distinct centers, and each bag lies in at most $\beta$ of their balls. Hence $f_j(x)>M$.

Fix the public choices. In a level-$(j+1)$ class of $\ell$ bags of size $c$, a single possible vector gives zero error. Otherwise every bag undergoes private refinement. Each $Z_x$ depends only on labels in $B(x)$, so there are at most $P$ possible vectors. For each $q$, the count of bags with $Z_x=q$ has variance at most $\ell\beta^2$ since each ball meets at most $\beta^2$ balls and disjoint balls use independent labels. As $\|q\|_1=c$, the expected $\ell^1$ deviation of the sum from its mean is at most $cP\beta\sqrt\ell\le\eta c\ell$ if $\ell>M$.

For $\ell\le M$, the trivial bound $2c\ell$ is needed only if $f_j(x)>M\ge f_{j+1}(x)$, at most once per bag. Over $J$ levels the expected errors sum to at most $(J\eta+2)n$ (`layout_deviation`). For $J\eta\ge2$, choosing $j$ uniformly from $\{0,\ldots,J-1\}$ with public randomness gives mean error at most $2\eta n$. Thus the expected loss is at most $(1+2+1+2)\eta n=\delta n$. For each seed we choose private labels with loss at most its conditional mean.

**Attribution.** OpenAI Codex generated the Lean formalization and the original explanation as part of ryo's research project. The Lean file includes adapted material from Google DeepMind's formal-papers repository, with attribution and license information in the source.
