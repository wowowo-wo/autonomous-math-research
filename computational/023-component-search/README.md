# Finite checks for component search and weighted treedepth

Run this command at the repository root with Python 3.10 or later and assertions enabled.

```sh
python computational/023-component-search/check.py
```

The program uses only the standard library and exact integer or rational arithmetic. It checks finite cases of the [paper](../../preprints/023-component-search/paper.pdf) independently of Lean.

## Searches and orders on five vertices

For all 1,024 labeled simple graphs, all 120 orders and all five targets, the program compares the queried vertex sets in two ways. One search repeatedly finds the current component of the target, queries its first vertex and follows the reply. The other removes vertices in order, recording each vertex for all targets still connected to it just before deletion. Both count the query to the target itself.

For each graph the program uses the cost vectors $(1,1,1,1,1)$, $(1,2,3,5,8)$ and $(1,7,31,127,1021)$. It computes the minimum worst search cost over all orders. A second calculation takes the maximum over connected components and, within each component, minimizes the root cost plus the value after deleting the root. The two values agree in all 3,072 cases.

For each case the program also constructs a single order from the five cyclic shifts of $(0,1,2,3,4)$. The shifts by zero through four places to the left have respective masses $1,2,3,5,9$ out of 20. The program checks the following properties during the construction.

* At every scale, the critical connected subsets of the current region intersect pairwise. The program enumerates all connected subsets for regions with at most five vertices.
* Every completed prefix, including its last vertex, belongs to the query set of every target in the corresponding critical component. Each vertex in the continuing component belongs to the sampled critical component with probability at least $3/4$.
* Each recursive child saves at least $q/8$ in expected cost at each target. The cost of the deletions so far in the parent call is at most $25q$.

The program simulates the final order and compares each target cost with its input expectation. The largest ratio in these runs is $15/8$. This is specific to the tested inputs and choices of order. The count of recursive calls excludes the initial call for each connected component.

## Minimum cuts and multiplicative weights on four vertices

On all 64 labeled graphs with costs $(1,2,5,11)$, the program computes the minimum cut for every ordered pair of vertex sets $T,B$, including intersecting and empty pairs. It compares a flow calculation with the minimum of $c((N[Z]\cup T)\setminus Z)$ over all $Z$ disjoint from $B$. For each third set it checks submodularity in the second argument and verifies that the flow ending in the third set is bounded by the cost of separating it from $T$.

On the same graphs, with both unit costs and the preceding costs, the program runs 16 rounds of multiplicative weights. An exact oracle minimizes the weighted sum by trying all 24 orders. The program checks the growth bound for the total weight after each update, then applies the order construction to all 16 outputs with repetitions. The oracle breaks ties lexicographically.

## Both outcomes of the cut comparison

A 30-vertex tree forces two cut computations at scale $q=16$. For $0\le i<13$ the tree has paths $x_i,h_i,g,t$, with costs $1,15,1,16$ respectively. Two more leaves $u,v$ of cost eight are adjacent to $t$. The input orders begin as follows and then list unused vertices in increasing label order.

| First vertices | Mass out of 1,024 |
| --- | ---: |
| $h_i,t$ for each $i$ | 2 each |
| $u,g,t$ | 128 |
| $v,g,t$ | 127 |
| $t$ | 743 |

The labels list the $x_i$ first, then the $h_i$, then $g,t,u,v$. Each $x_i$ and $h_i$ falls outside the sampled critical component with probability $257/1024$. For $g$ the probability is $255/1024$. These straddle the threshold $1/4$.

Processing the $x_i$ first and taking the first eligible order gives a tentative deletion of the 13 vertices $h_i$, of cost 195. A cut of cost 13 replaces it with all the $x_i$. After 12 further updates the tentative deletion coincides with the processed set. The zero-length paths force a cut of cost 193, above the budget $12q=192$. The algorithm now uses the sampled deletion $\{u,g\}$. The resulting order costs 25 at $t$ against an expectation of $19069/1024$.

These checks cover only the stated graphs, costs and distributions. They do not implement the randomized separator approximation, establish a running-time bound or certify the general theorems.

## Expected output

```text
614400 target searches on 1024 graphs
3072 treedepth comparisons and derandomizations
22540 doublings, 9714 recursive calls
Largest observed ratio on five vertices = 15/8
16384 minimum cuts, 262144 submodularity comparisons
2048 exact oracle calls, 122 of 128 runs use multiple orders
30 vertices, flow values 13 and 193, ratio at t = 25600/19069
```
