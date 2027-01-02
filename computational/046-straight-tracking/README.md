# Finite checks for the visual boundary paper

Run `python3 check.py` with the Python standard library. The tests use exact integer and rational arithmetic and raise an exception on failure.

- Ordered exchanges. Construct translated and perturbed matrices of sizes two through seven, check every ordered rectangle including unequal later indices, build the weights in reverse order and check all permutations. A separate three-cycle shows why pairwise exchanges do not suffice.
- The critical example. Eight rational directions on an ellipse give sixteen points in the narrow sector. Check all matched and unmatched distances by squaring, the margins for the central ball, and all sign choices for the radii. Existence of the points in the hull uses hyperconvexity in the mathematical proof.
- Supplementary rank-two comparison. For three values of the scale parameter, test a grid on both arms, the middle separation, the error against the sup plane, and the convexity and speed inequalities in each variable.

Expected output

```text
70944 permutations, 256 sign patterns, 7203 arm pairs PASS
```

These are tests of finite instances. The infinite statements require the proofs.
