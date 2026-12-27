# Testing symmetric Markov chains from one trajectory

How many transitions suffice to test whether an unknown Markov chain $P$ agrees with a given chain $Q$? Suppose both transition matrices are symmetric and stochastic on $n\ge2$ states. We measure separation by $\Delta(P,Q)=1-\rho(H)$, where $H_{ij}=\sqrt{P_{ij}Q_{ij}}$ and $\rho$ denotes the spectral radius.

One deterministic real RAM program works for all such chains, all rational $0<\varepsilon\le1/4$, and all starting states $s$. It observes a single trajectory $X_0=s,X_1,\ldots,X_T$ from $P$ with

$$
T=\lceil 10^{14}n/\varepsilon\rceil=O(n/\varepsilon)
$$

transitions. Given $n$, the numerator and denominator of $\varepsilon$, the real entries of $Q$, and $X_0,\ldots,X_T$, the program outputs one bit. Over the randomness of the trajectory alone,

$$
P=Q\ \Longrightarrow\ \Pr(\mathrm{accept})\ge 2/3,
\qquad
\Delta(P,Q)>\varepsilon\ \Longrightarrow\ \Pr(\mathrm{accept})\le 1/3.
$$

Either chain may be reducible, and the starting distribution need not be stationary.

Each departure from $i$ gives a sample from row $P_i$, but its destination affects whether the chain returns to $i$. Conditioning on the final counts can therefore bias the samples. We cap the number of departures used from each state and analyze a quadratic statistic one transition at a time. When $\Delta(P,Q)>\varepsilon$, any path that passes two checks on the counts must give substantial weight to rows where $P$ and $Q$ differ, even if it misses some states entirely.

### Occupation counts at a fixed horizon

Let $N_i$ count the times $0\le t<T$ with $X_t=i$. We choose the cap $m_i$ using the expected discounted number of visits to $i$ starting from $i$ under $Q$. Write

$$
r=1-\frac1{2T},\quad G=(I-rQ)^{-1},\quad g_i=G_{ii},\quad
m_i=\lceil g_i\rceil,\quad k_i=\min(N_i,m_i),\quad x_i=k_i/\sqrt{m_i}.
$$

The horizon remains fixed at $T$. To control the size of $x$ and its variation across edges of $Q$, define

$$
A=\sum_i\left(m_i\mathbf 1_{\{N_i>0\}}+N_i^2/m_i\right),
\qquad
B=\sum_{i,j}Q_{ij}\frac{(x_i^2-x_j^2)^2}{x_i^2+x_j^2},
$$

where $0/0=0$ throughout. By Cauchy–Schwarz, $T^2\le A\sum_i x_i^2$. We prove that

$$
\mathbb E_Q A\le15T,\qquad \mathbb E_Q B\le336n.
$$

Iterating $G=I+rQG$ until the first visit to $i$ or time $T$, whichever comes first, gives $r^Tg_i\Pr_Q(N_i>0)\le G_{si}$, even if $i$ is unreachable. Since $r^T\ge1/2$ and $m_i\le2g_i$, the expected contribution of the first terms in $A$ is at most $4\sum_i G_{si}=8T$.

For $u=a+rQu$ with $\|u\|_\infty\le b$, telescoping gives $|\mathbb E_Q S_\ell(a)|\le3b$ for $S_\ell(a)=\sum_{t<\ell}a(X_t)$, uniformly in $s$ and $\ell\le T$. If $\|a\|_\infty\le1$, expanding the square and conditioning on the state after each transition gives $\mathbb E_Q S_T(a)^2\le(1+6b)\mathbb E_Q S_T(|a|)$. We apply this to column $i$ of $G$ and to the difference of columns $i$ and $j$. By the maximum principle their respective sup norms are at most $g_i$ and $\mathcal R_{ij}=g_i+g_j-2G_{ij}$. Thus

$$
\mathbb E_Q N_i^2\le(1+6g_i)\mathbb E_Q N_i,
\qquad
\mathbb E_Q(N_i-N_j)^2\le3(1+6\mathcal R_{ij})(g_i+g_j).
$$

Since $m_i\ge g_i\ge1$, the second terms in $A$ contribute at most $7T$ in expectation. The clipping inequality in `clipEnergy_le` gives

$$
B\le 8\sum_{i,j}Q_{ij}\left(\frac{(N_i-N_j)^2}{g_i+g_j}+|g_i-g_j|+1\right).
$$

The maximum principle gives $|g_i-g_j|\le\mathcal R_{ij}$. By symmetry and $G=I+rQG$, $\sum_{i,j}Q_{ij}\mathcal R_{ij}\le2n$. Hence $\mathbb E_Q B\le8(4n+19\cdot2n)=336n$. By Markov's inequality, both occupation conditions below hold with probability at least $1-1/20$ under $Q$ (`Green.pass_bound`).

$$
T\le10^5\sum_i x_i^2,\qquad B\le10^5n.
$$

### Detecting rows with different transition probabilities

Let $h_i=1-\sum_j\sqrt{P_{ij}Q_{ij}}$ be the squared Hellinger distance between rows $P_i$ and $Q_i$. For any nonnegative $x$, the Rayleigh quotient bound for $H$ and the squared triangle inequality give

$$
\Delta(P,Q)\sum_i x_i^2
\le\sum_{i,j}Q_{ij}(x_i-x_j)^2+2\sum_i x_i^2 h_i
\le B+2\sum_i x_i^2 h_i.
$$

Thus if $\Delta(P,Q)>\varepsilon$, every $x$ satisfying the occupation conditions has $\sum_i x_i^2h_i>(10^9-10^5)n/2$. We need to detect this discrepancy without knowing $P$.

In row $i$, write $p=P_i$, $q=Q_i$, $m=m_i$, and $u_j=\max\{q_j,1/(nm)\}$. Let $A_i$ list the first $k_i$ destinations from $i$. For each unordered pair of distinct positions in $A_i$ with destinations $y,z$, we add $f(y,z)/m$ to a total $Z$ over all rows, where

$$
f(y,z)=\frac{\mathbf1_{\{y=z\}}}{u_y}
-\frac{q_y}{u_y}-\frac{q_z}{u_z}+\sum_j\frac{q_j^2}{u_j}.
$$

For independent $Y,Y'\sim p$, $\mathbb E f(Y,Y')=\sum_j(p_j-q_j)^2/u_j$. The number of pairs we observe, however, depends on the destinations themselves. Our witness table accepts a path exactly when both occupation conditions hold and $Z<1000n$.

In the proof only, we replace the coefficient $1/u_j$ of a collision at $j$ by $4/p_j$ whenever $p_j>4u_j$. Decomposing the resulting lower bound into its mean, its centered one-variable terms, and a remainder gives

$$
f(y,z)\ge\mu+b(y)+b(z)+D(y,z),
$$

where $\mathbb E_{Y\sim p}b(Y)=\mathbb E_{Y\sim p}D(Y,z)=0$ for every $z$ and $D$ is symmetric. The entrywise estimates in `Kernel.comparison` give

$$
\mu\ge\max(0,2h_i-1/m),\quad
\mathbb E_p b^2\le8\mu,\quad
\mathbb E_{p\otimes p}D^2\le41n.
$$

At each prefix, let $A_i$ and $k_i$ denote the current list and its length. Define $M$ as for $Z$ with $D$ in place of $f$. Using the parameters of row $i$, set

$$
L_i=\frac{(\sum_{y\in A_i} b(y))^2}{m\mu+1},\qquad
V_i=\mathbb E_{Y\sim p}\left(\sum_{y\in A_i}D(Y,y)\right)^2.
$$

We bound $M$ and the linear terms using the potential (`Stopped.potential_step`)

$$
M^2+\sum_i\left(\frac{m_i-k_i}{m_i^2}V_i+
49n\frac{m_i-k_i}{m_i}+nL_i\right).
$$

Initially the potential is $49n^2$. Given the past and the current state $i$, the next destination has law $P_i$. If $k_i<m_i$, centering gives a conditional expected increase of $V_i/m_i^2$ in $M^2$, exactly offset by the decrease in the coefficient of $V_i$. The changes in $V_i$ and $L_i$ contribute at most $41n/m_i+8n/m_i$ in conditional expectation, which the linear term in $m_i-k_i$ offsets. Once row $i$ reaches its cap, departures from $i$ leave the potential unchanged.

Under $Q$, $M=Z$, so $\mathbb E_Q Z^2\le50n^2$. Under any $P$, completing the square in the linear terms gives

$$
\sum_i x_i^2h_i\le4\left(Z-M+\sum_i L_i+n\right).
$$

If $\sum_i x_i^2h_i\ge10^6n$ and $Z<1000n$, the potential is at least $10^4n^2$. Since its expectation never exceeds $49n^2$, this event has probability at most $1/100$ (`Stopped.alternative`).

### A uniform real RAM test

For fixed $n,\varepsilon,Q,s$, the witness table assigns a bit to each path of $T$ transitions from $s$. To obtain a uniform test, we give a finite certificate for candidate tables that uses only arithmetic and comparisons. Consider all symmetric substochastic matrices $R$ on the grid of mesh $1/(100Tn)$ with row deficits $\delta_i=1-\sum_jR_{ij}\le1/T$. Define

$$
d_i(R,Q)=\sum_j\frac{(R_{ij}-Q_{ij})^2}{R_{ij}+Q_{ij}}.
$$

We retain $R$ if $\sum_i x_i^2d_i(R,Q)\ge10^7n$ for every pair of integer vectors $N,m$ with $0\le N_i\le2T+1$ and $1\le m_i\le2T+1$ whose associated $x$ satisfies both occupation conditions. These vectors need not come from a path. A table passes if it rejects with probability at most $1/8$ under $Q$ and the total mass of its accepted paths under each retained $R$ is at most $1/8$. Each path starting at $s$ has mass $\prod_{t<T}R_{X_t X_{t+1}}$ under $R$.

For symmetric stochastic $P\ge R$ entrywise, write $d_i=d_i(R,Q)$. If $L$ is a positive integer, $0\le w_i\le L$, and $L\delta_i\le1$ for all $i$, then (`sum_rowGap_tri`)

$$
\sum_i w_i h_i\le\sum_i w_i d_i+n,\qquad
\sum_i w_i d_i\le8\sum_i w_i h_i+4n.
$$

To see why the witness table passes (`fixed_complete`), complete each retained $R$ to $P$ by adding $\delta_i$ to $R_{ii}$. On actual paths $m_i\le2T$ and $x_i^2\le N_i\le T$. With $L=T$ and $w_i=x_i^2$, the second inequality gives $\sum_i x_i^2h_i\ge(10^7-4)n/8>10^6n$ on every accepted path. Completion can only increase path masses, so the accepted mass under $R$ is at most $1/100$. Under $Q$, rejection has probability at most $1/20+50/1000^2<1/8$.

Conversely, suppose $\Delta(P,Q)>\varepsilon$. Rounding each entry of $P$ down to the grid gives $\delta_i\le1/(100T)$. The first inequality applies with $L=2T+1$ to every pair in the certificate, since $x_i^2\le m_i$. The spectral lower bound then gives $\sum_i x_i^2d_i>10^7n$, so we retain $R$. Rounding loses at most $1/(100T)$ in total mass per step. Thus any certified table accepts under $P$ with probability at most $1/8+1/100<1/6$ (`fixed_sound`).

The certificate uses only $x_i^2=k_i^2/m_i$ and requires no square roots. The program (`fixed_program`) enumerates table codes in increasing order and returns the first certified table's bit for the observed path. It never reads $P$ or uses its coin tape. For each path, a sufficiently large step bound ensures termination and adequate integer register capacity. For fixed input parameters, taking the maximum over all paths gives a common bound for every path and coin sequence. The $O(n/\varepsilon)$ bound counts observed transitions. The exhaustive search gives no polynomial running time guarantee.
