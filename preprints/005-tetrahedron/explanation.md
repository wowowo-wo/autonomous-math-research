$$
\begin{aligned}
A&=(0,0,0),& B&=(0,12,12),\\
C&=(12,0,12),& D&=(12,12,0),\\
P&=(12,3,9),& Q&=(12,6,6),& R&=(12,9,3),\\
U&=(0,6,6),& V&=(8,4,12),& W&=(8,8,0).
\end{aligned}
$$

The affinely independent points $A,B,C,D$ form a regular tetrahedron $K$ of edge length $12\sqrt2$. The counterexample is the union $\Gamma$ of two polygonal arcs from $A$ to $B$,
$$
A\to P\to V\to U\to W\to R\to B,
\qquad A\to Q\to B.
$$
Both arcs cross tetrahedron edges, yet neither follows $AB$. Since every segment has at least one endpoint with positive first coordinate, $\Gamma$ meets the plane $x=0$ only at $A,U,B$. Thus
$$
\tfrac34A+\tfrac14B=(0,3,3)\in[A,B]\setminus\Gamma.
$$

We verify that $\Gamma$ is a simple closed quasigeodesic through precisely the two tetrahedron vertices $A$ and $B$. This disproves the assertion that every such curve contains the edge joining them.

Each row below gives the eight triangles of one color.
$$
\begin{array}{llllllll}
ACP&AQW&QWR&BRQ&CPV&AUC&UVC&AUW\\
APQ&DRW&BDR&BQV&VQP&UBV&BUD&UWD
\end{array}
$$
Here $P,Q,R$ quarter $CD$, $U$ bisects $AB$, and $V,W$ lie two-thirds of the way along $BC,AD$, respectively. Splitting the four faces at these points gives the listed subdivision. Distinct triangles meet exactly in the convex hull of their shared vertices. The edges shared by opposite colors trace the eight segments of $\Gamma$. Consecutive segments meet only at their common endpoint, and nonconsecutive segments are disjoint. Hence $\Gamma$ is a simple closed curve containing exactly $A,B$ among the tetrahedron vertices.

At each of $P,Q,R,U,V,W$, unfolding the two incident faces gives a straight line precisely when the corner angles on each side sum to $\pi$. These sums can be checked from dot products. For example, at $P$ each color contributes angles $\alpha$ and $\pi-\alpha$, where $\alpha=\arccos\sqrt{1/13}$. At each of $V,W$, one side has two supplementary corners. On the other side, the three-corner sum follows from the cosine addition formula:
$$
\arccos\sqrt{64/91}+\arccos\sqrt{25/52}
=\arccos\sqrt{1/28}.
$$
At $R$ the corners again form supplementary pairs. At $Q,U$ each side contributes a right angle and two complementary angles. At $A,B$ the total face angle is $3(\pi/3)=\pi$, so each color contributes at most $\pi$. Elsewhere on $\Gamma$ the corner sum is empty. All hypotheses therefore hold, while $(0,3,3)$ disproves the conclusion.
