# Exact checks for equivariant averaging

Run `python3 check.py` with Python 3.10 or later and assertions enabled. The script needs only the standard library. It checks finite instances of the constructions using integers and rational numbers. The arguments below explain the formulas tested.

## Long generators and a short diagonal

Put $C=1009$. On $\mathbb Q^2\times\mathbb Q^3\times\mathbb Q^2$ with the $\ell^1$ distance, let $(a,b)\in\mathbb Z^2$ translate the first block by $(C(a-b),b)$ and rotate the other two blocks cyclically by $b$ and $a+b$ positions. Arithmetic means give equivariant barycenters. Projection to the first block bounds displacement below by

$$
\tau(a,b)=C|a-b|+|b|.
$$

This bound is attained when both rotated blocks are zero. Thus the generators have lengths 1009 and 1010, while their sum has length one.

Starting at $x=(0,0,4,-5,1,3,-3)$, take $F(u)=\lfloor u/q\rfloor\cdot x$ with coordinatewise floors. Replace $F$ by the mean of $F(u+iw)$ for $0\le i<mq$, first with $(w,m)=((1,1),3)$ and then with $((1,0),2)$. The first mean makes the translation block affine and cancels the three-cycle. The second cancels the remaining swap. Each step checks the endpoint identity

$$
mq\,d(G(u),G(u+w))=d(F(u),F(u+mqw))
$$

for the new map $G$. Here equality follows by subtracting the two arithmetic means. The program also checks periodicity, preservation of all earlier upper bounds on the tested directions, and the lower bound from completing a period. For $q=1,3,5$ it tests every residue of $u$ against all directions in $[-3,3]^2\cap\mathbb Z^2$ and the direction $(10^6,10^6+1)$. At the last step each tested distance is exactly $\tau(w)/q$.

## A lattice frame of large index

For the same length, take $B=1000(2C+2)$ and write $B=Ck+r$ with $0\le r<C$. In coordinates $(s,t)=(a-b,b)$ the convex hull of the integral ball of radius $B$ is the polygon

$$
C|s|+|t|\le B,\qquad |s|\le k.
$$

Indeed every integral point of the ball satisfies the extra cut, and the six vertices $(0,\pm B),(\pm k,\pm r)$ are integral. Since the determinant is linear in each column separately, a maximizing pair occurs among these vertices. Its index is $kB$.

The script computes the coordinates in this frame by Cramer's rule, scaled by $B$. It checks the coordinate bounds on the six corners and on $(1,0),(1,1)$, the two directions giving the weighted $\ell^1$ decomposition of $\tau$. It also checks the resulting Euclidean comparisons on an integer grid by squaring both sides. For three choices of $q\ge B$, the image after division by $q$ contains $(B/q)\mathbb Z^2$. Rounding down to this grid places every tested rational target within one in each coordinate.

## Small local error and unbounded additive error

Let $Ue_j=e_{j+1}$ on $\ell^2(\mathbb Z)$ and $S(w)=Uw+e_0$. On $\mathbb R\times\ell^2(\mathbb Z)$ use the distance $|x-y|+\|w-z\|_2$ and the isometry $g(x,w)=(x+1,S(w))$. The stable length is one since $\|S^k0\|_2=\sqrt{|k|}$. The same identity gives $\|S^kw-w\|_2\ge\sqrt{|k|}-2\|w\|_2$ for every fixed $w$.

For $q=3$ and $m=4,16,64$, take the mean of $g^{\lfloor(r+i)/q\rfloor}(0,0)$ over $0\le i<mq$. The program stores all nonzero sequence coordinates with common denominator $mq$. It checks positive and negative periods and verifies, for all residues and $|d|\le4q$, that the distance over $d$ steps lies between $|d|/q$ and $(1+1/\sqrt m)|d|/q$. The upper bound is attained for a single step.

At $r=0$ the sequence component $w$ of this mean satisfies $Sw-w=m^{-1}\sum_{j=0}^{m-1}e_j$. For $k\ge m$, adding $k$ translates of this block gives a plateau of $k-m+1$ ones and two ramps. Hence the squared excess over $k$ after $k$ periods is

$$
\|S^kw-w\|_2^2=k-m+1+\frac{2}{m^2}\sum_{j=1}^{m-1}j^2
=k-\frac{m^2-1}{3m}.
$$

The script computes the shifted vectors directly at $k=m,m+1,2m,m^2$ and checks this formula.

## Expected output

```text
q=1: worst diagonal cost 19 -> 1. Isometric on 50 tested increments.
q=3: worst diagonal cost 1040 -> 1/3. Isometric on 450 tested increments.
q=5: worst diagonal cost 1040 -> 1/5. Isometric on 1250 tested increments.
Maximal determinant 4042020000 for the six corners at B=2020000.
Shift q=3, m=4: squared unit excess 1/36, squared excess after 16 periods 59/4.
Shift q=3, m=16: squared unit excess 1/144, squared excess after 256 periods 4011/16.
Shift q=3, m=64: squared unit excess 1/576, squared excess after 4096 periods 260779/64.
```
