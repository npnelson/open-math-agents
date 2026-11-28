"""Exact finite checks for SmallDoubling.md."""

from collections import Counter
from itertools import combinations, product
from math import gcd


def quantization_counterexample():
    points = [(0, 0), (1, 0), (0, 1), (3, 0)]
    codes = [4 * ((2*x + 4*y) % 7) // 7 for x, y in points]
    tags = [divmod(code, 2) for code in codes]
    assert tags == [(0, 0), (0, 1), (1, 0), (1, 1)]
    assert tuple(a+b for a, b in zip(points[0], points[3])) != tuple(
        a+b for a, b in zip(points[1], points[2])
    )
    print("Four distinct binary tags form a square. Their source points fail its affine relation.")


def digit_plane_test():
    points = list(product(range(6), repeat=2))
    tags = []
    for x, y in points:
        residue = (349462*x + 528702*y) % 1000003
        code = 5**5 * residue // 1000003
        digits = []
        for _ in range(5):
            code, digit = divmod(code, 5)
            digits.append(digit)
        tags.append(tuple(digits))
    assert len(set(tags)) == len(points)

    def minus(a, b):
        return tuple(x-y for x, y in zip(a, b))

    def det(b, c, i, j):
        return b[i]*c[j] - b[j]*c[i]

    axes = list(combinations(range(5), 2))
    checked = 0
    for a, b, c in combinations(range(len(tags)), 3):
        v, w = minus(tags[b], tags[a]), minus(tags[c], tags[a])
        pivot = next(((i, j) for i, j in axes if det(v, w, i, j)), None)
        if pivot is None:
            continue
        i, j = pivot
        d = det(v, w, i, j)
        for k, tag in enumerate(tags):
            if k in (a, b, c):
                continue
            z = minus(tag, tags[a])
            u, t = det(z, w, i, j), det(v, z, i, j)
            if all(d*value == u*p+t*q for value, p, q in zip(z, v, w)):
                for axis in (0, 1):
                    assert d*(points[k][axis]-points[a][axis]) == (
                        u*(points[b][axis]-points[a][axis]) + t*(points[c][axis]-points[a][axis])
                    )
                checked += 1
    assert checked > 0
    print(f"36 five-digit labels. All {checked} incidences of another tag on a "
          "noncollinear triple's plane preserve its affine relation.")


def outer(x, y):
    return 2*x[0]-y[0], 2*x[1]-y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def line(x, y):
    a, b = y[1]-x[1], x[0]-y[0]
    c = -a*x[0]-b*x[1]
    d = gcd(a, b)
    if a < 0 or (a == 0 and b < 0):
        d = -d
    return a//d, b//d, c//d


def four_layer_test():
    b = [(x, y) for x, y in product(range(-5, 6), repeat=2) if x*x+y*y == 25]
    assert len(b) == 12
    sums = {(x+u, y+v) for (x, y), (u, v) in product(b, repeat=2)}
    reservoir = {sub(x, y) for x, y in product(sums, repeat=2)}
    counts, off_diagonal = Counter(), Counter()
    for x, y, u, v in product(b, repeat=4):
        key = sub(outer(x, y), u), sub(outer(y, x), v)
        assert key[0] in reservoir and key[1] in reservoir
        counts[key] += 1
        if x != y:
            off_diagonal[key] += 1
    assert sum(counts.values()) == len(b)**4
    shifts = max(off_diagonal, key=lambda key: (off_diagonal[key], counts[key], key))
    assert counts[shifts] * len(reservoir)**2 >= len(b)**4
    left, right = shifts
    projection = (1009, 10007)
    zero = (0, 0)
    points = {(x+s[0]+t*projection[0], y+s[1]+t*projection[1])
              for t, s in [(-1, left), (0, zero), (1, zero), (2, right)] for x, y in b}
    assert len(points) == 4*len(b)
    pairs_per_line = Counter(line(x, y) for x, y in combinations(points, 2))
    assert max(pairs_per_line.values()) == 6
    four = sum(n == 6 for n in pairs_per_line.values())
    assert four >= counts[shifts]
    representations = Counter((x[0]+y[0], x[1]+y[1]) for x, y in product(points, repeat=2))
    energy = sum(n*n for n in representations.values())
    midpoint_pairs = sum(representations[2*x, 2*y] for x, y in points)
    assert midpoint_pairs**2 <= len(points)*energy
    print(f"{len(b)} shell points, {len(reservoir)} possible shifts, "
          f"{sum(counts.values())} assignments. Selected shifts {shifts}.")
    print(f"{len(points)} projected points, {counts[shifts]} designated progressions "
          f"({off_diagonal[shifts]} off diagonal), {four} four-point lines, maximum occupancy 4.")
    print(f"{midpoint_pairs} ordered pairs with a midpoint in the set, additive energy {energy}.")


if __name__ == "__main__":
    quantization_counterexample()
    digit_plane_test()
    four_layer_test()
