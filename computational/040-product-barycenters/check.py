"""Exact certificates for two additive product examples."""

from fractions import Fraction as Q
from itertools import product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def mean(values):
    values = tuple(values)
    return sum(values, Q(0)) / len(values)


def line_margin(atoms, target):
    # Piecewise affine, constant beyond the two extreme knots.
    def slack(t):
        return mean(abs(x - t) for x in atoms) - abs(target - t)

    return min(slack(t) for t in (*atoms, target))


def tree_distance(a, b):
    i, s = a
    j, t = b
    return abs(s - t) if i == j else s + t


center = (0, 0)
leaves = tuple((i, 1) for i in range(3))


def tree_margin(atoms):
    # All atoms are leaves. Slack is affine along each branch.
    return min(
        mean(tree_distance(a, p) for a in atoms) - tree_distance(center, p)
        for p in (center, *leaves)
    )


def plane_example():
    third = Q(1, 3)
    horizontal = line_margin((-1, 0, 1), 0)
    vertical = line_margin((0, 0, 0), third)
    first = horizontal + vertical
    second = tree_margin(leaves)
    check(first == -third, "plane margin")
    check(second == third, "tripod margin")
    check(first + second == 0, "product margin")
    print(f"Plane and tripod margins: {first}, {second}. Sum: {first + second}.")


def sup(a, b):
    return max(abs(x - y) for x, y in zip(a, b))


def distance(a, b):
    return sup(a[0], b[0]) + tree_distance(a[1], b[1])


def rectangle_example():
    half = Q(1, 2)
    left, right = (-1, 0), (1, 0)
    laws = tuple(((left, leaves[0]), (right, leaf)) for leaf in leaves[1:])
    targets = ((0, half), (0, -half))
    corners = tuple(product((-1, 1), (-half, half)))
    lower = Q(sup(left, right), 2)
    for law, target in zip(laws, targets):
        check(tuple(x for x, _ in law) == (left, right), "first marginal")
        # Convexity bounds distance to target on the full rectangle.
        upper = max(sup(target, v) for v in corners)
        check(upper == lower == sup(target, left) == 1, "rectangle distance bounds")
        check(tree_margin(tuple(y for _, y in law)) == 0, "two-leaf margin")

    first, second = laws
    # Couplings of equal two-point laws form a line segment.
    costs = tuple(
        mean(distance(a, b) for a, b in zip(first, order))
        for order in (second, second[::-1])
    )

    # Distance to the second law's right atom gives a dual witness.
    def integral(law):
        return mean(distance(a, second[1]) for a in law)

    gap = integral(first) - integral(second)
    prescribed = distance((targets[0], center), (targets[1], center))
    check(min(costs) == gap == prescribed == 1, "pairwise equality")
    check(targets[0] != targets[1], "distinct prescribed first coordinates")
    print(f"Rectangle and tripod margins: 0, 0. Coupling costs: {costs[0]}, {costs[1]}.")
    print(f"Dual gap and prescribed distance: {gap}.")


if __name__ == "__main__":
    plane_example()
    rectangle_example()
