# A decoder for vertex neighborhoods

[Paper](../../preprints/039-vertex-neighborhoods/paper.pdf) · [Lean proofs](../../lean/AutonomousMath/DeckOne/)

Run `python3 check.py` with assertions enabled. The [script](check.py) uses only the Python standard library.

The encoder independently shuffles the neighbors of every vertex and forms the adjacency matrix in each local order. It records positive queries and the positions of their endpoints in the two relevant neighborhoods. The decoder has these matrices, the positive records and a final sequence of bits. It has no access to the original graph or to the permutations of its vertices.

This test uses the counting procedure without a cut condition. The input supplies one local matrix per vertex in vertex order. The algorithm uses the threshold $\lceil\sqrt n\rceil$ and stops when at most $\lfloor n^2/4\rfloor$ pairs remain. The proof of the stability estimate goes further. It controls how many triangles can contain each edge in the graph of free pairs. The script does not test this extra step.

The two passes must arrive at exactly the same ordered list of unresolved pairs. The decoder fills those entries with the final bits and must recover the entire edge set. The test also checks that each matching insertion respects the degree limit and that the total number of inserted auxiliary edges stays within its budget.

## Inputs and output

- All 64, 1,024 and 32,768 labeled simple graphs on 4, 5 and 6 vertices, respectively.
- Sixty inputs at each of 12 larger orders from 7 through 36. The random seed is 328. At each order the script uses ten rounds of six edge probabilities, including the empty and complete graphs.

The output gives the order, the number of inputs, then six counts. Each pair of counts records negative and positive answers, first for triangle queries, then for high-degree queries and finally for inferences using two recorded positions.

These 34,576 tests exercise one choice of local coordinates per input. They test replay, including on disconnected graphs. They do not enumerate all permutations, measure compression in bits, or verify the extremal formulas.
