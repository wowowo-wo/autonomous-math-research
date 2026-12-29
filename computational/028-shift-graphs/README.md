# Finite checks for shift graphs

Run `python3 check.py` with Python 3.10 or later. The script uses only the standard library. It checks finite examples of the two behaviors in the coloring dichotomy. The asymptotic statements concern entire sequences of graphs and require the proofs in the paper.

A vertex of $X_n(D)$ is a word of $n$ symbols tracing a directed walk in $D$. A slide drops the first symbol and appends a legal successor. The graph joins distinct words related by a slide in either direction. Write $q(X,r,C)$ for the fewest colors giving monochromatic $r$-components of diameter at most $C$. Both the jumps of length at most $r$ and the diameters use distances in the full graph.

## Refinement and ties

The script checks all 265 directed graphs on three symbols in which every symbol has a predecessor and a successor. Loops are allowed. For $k$ in $\{1,2\}$ and $B$ in $\{2,3\}$, it enumerates all three-color assignments separating distinct endpoints of directed walks of exactly $kB$ steps. Each symbol receives two additional labels, the lengths of the longest increasing and decreasing monochromatic chains of directed $k$-step jumps starting there. In 8,103 cases both lengths stay below $B$ and the new labels separate every required pair. In 291 of these cases the initial colors alone failed at gap $k$.

The bit comparison uses the least significant differing bit, recording its position and its value on the left. Equal inputs get a separate symbol. The script checks all triples of 16 labels, a constant word, and 270 shifts of binary words of length 44. The latter include two distinct windows with the same tuple of labels. The tie at gap two reflects an alternating middle.

## Small palettes

* On a directed cycle of length 180, duplicate the last symbol so a walk has two choices there. The graph of 41-symbol windows has 221 vertices and diameter 90. At scale two the reduced tuples use 12 colors and have component diameters at most two. Coloring alternating bands of three phases uses two colors with component diameters at most six. Hence $q(X,2,60)=2$.
* On a directed cycle of length 84, use 1,641-symbol windows. At scale one the two possible alternating sequences of initial labels still give two distinct labels after all rounds. The shift graph has diameter 42, so $q(X,1,40)=2$.

The first example computes all ambient distances by breadth-first search and checks the common middle of every tuple component. The second uses the same distance check and tests properness directly.

## A finite obstruction

On the integers modulo 69 allow increments 1 through 17. The script checks that the shift graph of two-symbol words has 1,173 vertices and no triangles. In a coloring with component diameter at most one at scale one, every monochromatic component would be a clique of size at most two. Two colors would therefore refine to four proper colors.

The symbols 0 through 16 contain a transitive tournament. The script verifies every increasing pair and every shift from $(a,b)$ to $(b,c)$ with $a<b<c$ in this tournament. In a proper coloring, assign each $a$ the set of colors of its increasing pairs $(a,b)$. For $a<b$, the color of $(a,b)$ belongs to the first set and is absent from the second. Four colors would give at most $2^4=16$ sets for 17 symbols. Thus $q(X,1,1)>2$.

Finally, subdivide each original arrow once and take windows of three symbols. The two types of symbols alternate, so the type of the first symbol gives a proper two-coloring. Each increasing pair now gives a window $(a,e_{ab},b)$, where $e_{ab}$ is the new intermediate symbol. The script checks that consecutive increasing pairs give windows at distance exactly two. At scale two a coloring with diameter bound one must separate each such pair of windows. The same set argument gives $q(X,2,1)\ge 5$.
