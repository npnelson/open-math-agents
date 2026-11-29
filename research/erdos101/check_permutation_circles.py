"""An integer permutation orbit containing the twelve lattice points of radius five, up to scale."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, gcd
import sys


def divide_by_fourth_difference(coeff):
    """Divide a Laurent polynomial by (1-t)^4, verifying each division is exact."""
    low, high = min(coeff), max(coeff)
    row = [coeff.get(i, 0) for i in range(low, high + 1)]
    for _ in range(4):
        partial = 0
        quotient = []
        for value in row:
            partial += value
            quotient.append(partial)
        assert quotient.pop() == 0
        row = quotient
    return {low+i: v for i, v in enumerate(row)}


def discrepancy(slopes):
    first = Counter(5*u for u, v in slopes)
    first.subtract(3*u + 4*v for u, v in slopes)
    return dict(first)


def max_coplanar_distinct(d):
    """Count coplanar permutations of range(d) using exact exterior coordinates."""
    base = tuple(range(d))
    # The coordinate sum is fixed, so the first d-1 coordinates determine the last.
    vectors = [tuple(p[i] - i for i in range(d-1)) for p in permutations(base) if p != base]
    pairs = list(combinations(range(d-1), 2))
    counts = Counter()
    for x, y in combinations(vectors, 2):
        wedge = [x[i]*y[j]-x[j]*y[i] for i, j in pairs]
        divisor = gcd(*wedge)
        assert divisor > 0  # A line meets the common sphere in at most two points.
        if next(c for c in wedge if c) < 0:
            divisor = -divisor
        counts[tuple(c // divisor for c in wedge)] += 1
    # Each plane with k points contributes exactly choose(k-1, 2) nonbase pairs.
    largest = max(counts.values())
    return next(k for k in range(3, len(vectors)+2) if comb(k-1, 2) == largest)


def main():
    axes = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    diagonals = list(product((-1, 1), repeat=2))
    a = divide_by_fourth_difference({j: -v for j, v in discrepancy(diagonals).items()})
    b = divide_by_fourth_difference(discrepancy(axes))
    assert min(a.values()) > 0 and min(b.values()) > 0

    # The same shift of twelve sends every realized coordinate to a nonnegative integer.
    rows = [(12+j, u, v) for slopes, weights in [(axes, a), (diagonals, b)]
            for (u, v) in slopes for j, count in weights.items() for _ in range(count)]
    circle = [(x, y) for x, y in product(range(-5, 6), repeat=2) if x*x+y*y == 25]
    words = [tuple(c+u*x+v*y for c, u, v in rows) for x, y in circle]
    assert len(set(words)) == len(circle) == 12
    common = Counter(words[0])
    assert all(Counter(word) == common for word in words)
    gram = (sum(u*u for _, u, v in rows), sum(u*v for _, u, v in rows),
            sum(v*v for _, u, v in rows))
    assert gram == (288, 0, 288)
    for i, j in combinations(range(12), 2):
        d = sum((x-y)**2 for x, y in zip(words[i], words[j]))
        assert d == 288*sum((x-y)**2 for x, y in zip(circle[i], circle[j]))

    # A one-dimensional nonspherical control fails even before coefficient positivity.
    # Equal squared word norms at all three arguments force every row slope to vanish.
    norms = [sum((c+u*x)**2 for c, u, _ in rows) for x in (-1, 0, 1)]
    assert norms[0] - 2*norms[1] + norms[2] == 2*gram[0] > 0
    print(f"{len(circle)} distinct words of length {len(rows)}, squared scale {gram[0]}.")
    print(f"Common alphabet {min(common)} through {max(common)}, max multiplicity {max(common.values())}.")
    print("All 66 pairwise distances and all twelve histograms verified exactly.")
    if "--distinct" in sys.argv[1:]:
        for d, expected in [(3, 6), (4, 8), (5, 8), (6, 8)]:
            size = max_coplanar_distinct(d)
            assert size == expected
            print(f"Distinct letters 0 through {d-1}: maximum coplanar subset {size}.")


if __name__ == "__main__":
    main()
