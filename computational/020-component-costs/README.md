# Finite tests of the cost formulas

Run `python3 computational/020-component-costs/check.py` at the repository root with Python 3.10 or newer. The script uses the standard library. Keep assertions enabled.

* On all 64 directed side information patterns on three receivers, enumerate binary scalar fitting matrices and compare their minimum rank with the shortest binary linear encoder. The decoder test uses every possible message and checks whether two messages give a receiver identical information but different requested bits. It imposes no linearity on the decoder. A separate test uses width two on a directed cycle.
* On all 69 patterns with one to three receivers, construct three metrics and two ultrametrics per pattern. For each of the 345 scalar instances, enumerate the effects of additional binary relations at the required ranges and times, modulo the forced relations. Test their spans and compare the minimum total with $6n+1$ plus the independently computed broadcast length for $n$ receivers. The test starts from the finite relation description in the [paper](../../preprints/020-component-costs/paper.pdf).
* Enumerate all 482 labeled four-point metrics with positive distances in $\{1,2,3\}$. The intersection of all balls containing a given pair has diameter equal to the distance between them. On the 60 ultrametrics check that the tree formed by joining each successive point to a nearest predecessor connects every ball at its prescribed scales.
* Test the two shift defects and the commutator calculation separately in dimensions 1 through 24 over the fields of orders 2, 3, 5 and 7. Each test covers 96 parameter pairs.
* Check scalar detection by matrix units in dimension two. In particular, the two binary matrix roots of $x^2+x+1$ are noncentral. They yield representations of the four-element field even though the polynomial has no binary scalar root.

These enumerations test small instances. The [formal proofs](../../lean/AutonomousMath/ComponentCosts/) do not import this code.
