# Subdivided square grids and their injective hulls

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script uses only the standard library. It builds a finite unit-edge graph and obtains its distances by breadth-first search. All numerical checks use integers, with denominators cleared where needed.

## Graph and distance checks

Use the modulus $\omega(d)=16\sqrt d$. The selected heights start at $t_0=0$. For $n^3\le j<(n+1)^3$ the step $t_{j+1}-t_j$ is the least positive integer $m$ with $256m\ge(n+1)^6$. Write $D=n^2$. At each such height $t_j$, subdivide the upward edge once in every column $|x|<D$. The graph window has integer columns from $-10$ to 10 and rows from $-1$ to $t_{64}=657$. Every subdivided edge gets its own new vertex.

In bands $n=1,2,3$ take $x_i=(0,t_{n^3+i})$ for $0\le i\le3D$. From each $x_i$ the program checks the distance increase to every original vertex in the window. For Manhattan distance $d_1$ the increase must lie in $[0,1+\omega(d_1)]$. It also checks the sharper identity for $i\le j$,

$$
d(x_i,x_j)=(j-i)m+\min(j-i,2D).
$$

A second check uses an integer function whose change across every original edge is at most its length after subdivision. Let $A(y)$ count the heights strictly below $y$ among the first $3D$ selected heights of this band. With $R=\max(0,D-|x|)$, put

$$
F_i(x,y)=y+\max(-R,\min(R,A(y)-i-D)).
$$

The difference $F_i(x_j)-F_i(x_i)$ attains the displayed bound.

## Profiles and finite extremal functions

Use the sample consisting of the column points, two points in columns $\pm D$ and a subdivision vertex. For $0\le i\le D$ put $L_i=x_i$, $R_i=x_{2D+i}$ and $H=D(m+1)$. A profile $g$ has values in $[0,D]$ and successive increments in $[0,1]$. Prescribe

$$
u_i=H-i(m+1)+g_i,\qquad v_i=H+i(m+1)-g_i
$$

at the left and right terminals respectively. In addition to all distance inequalities the script checks the exact cross slack

$$
u_i+v_j-d(L_i,R_j)=\max(0,j-i)+g_i-g_j.
$$

In particular every matched pair has equality. The integer tests enumerate **all** admissible integer profiles, including constant profiles and profiles increasing at unit speed.

For each profile, initialize the value at a sample point $p$ by the minimum of $d(p,z)+f(z)$ over the prescribed terminals $z$. Then process each remaining point once, reducing its value to $\max(0,\max_{q\ne p}(d(p,q)-f(q)))$. The script checks the finite extremality equations $f(p)=\max_q(d(p,q)-f(q))$ everywhere and verifies that the distance to the function $d(x_D,\cdot)$ equals $g_D$.

## Cubes and separated points

For independent integers $0\le a_j\le n$, $0\le j\le n$, prescribe $g_{jn}=jn/2+a_j/2$ and interpolate linearly. On the resulting $(n+1)^{n+1}$ profiles, test every pair of extended functions for sup distance $\max_j |a_j-b_j|/2$. For the separated set use the $n$ ramps $g_i=\min(n,\max(0,i-jn))$, $0\le j<n$. Check that every ramp lies at distance $n$ from the basepoint and any two are distance $n$ apart.

## Signed profiles and graph points

A separate window uses one band with $D=64$ and $m=1$. At each of the three heights $i_j=16,28,40$, take four probes in columns $x=\pm2$ at rows $i_j$ and $2D+i_j-4$. Choose $u$ and the entries of a nondecreasing triple $g$ from $\{-2,0,2\}$. Assign the lower and upper probes the respective values

$$
2(D-i_j)+|x-u|+g_j,\qquad 2(D+i_j-4)+|x-u|-g_j.
$$

Include the nine graph points $(a,D+b/2)$ for $a,b\in\{-2,0,2\}$, with values $|u-a|+\max_j|g_j-b|$. These points are original vertices, so one vertical step changes weighted height by two. Check extremality on all 21 points, equality for matched probes in opposite columns and agreement with graph distances for constant triples. Finally compare every pair of functions and verify the exact distance $|u-u'|+\max_j|g_j-g'_j|$.

These tests concern finite samples. The simultaneous extension over the infinite graph and the claims about asymptotic cones use the mathematical arguments in the paper.

## Expected output

```text
Window: 14608 vertices, 27767 unit edges.
n=1, m=1: 3 integer profiles, 4 cube points, separated set of size 1.
n=2, m=3: 48 integer profiles, 27 cube points, separated set of size 2.
n=3, m=16: 2816 integer profiles, 256 cube points, separated set of size 3.
Signed profiles: 30 functions, 9 graph points.
```
