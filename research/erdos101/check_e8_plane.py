"""Exact certificates for the 24-point plane. Run with Python 3."""

from collections import Counter
from itertools import combinations, permutations, product
from math import gcd


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def doubled_roots():
    roots = set()
    for i, j in combinations(range(8), 2):
        for a, b in product((-2, 2), repeat=2):
            r = [0] * 8
            r[i], r[j] = a, b
            roots.add(tuple(r))
    roots.update(r for r in product((-1, 1), repeat=8) if r.count(-1) % 2 == 0)
    return roots


V = (9, 8, -17, 1, 4, 5, 12, 0)
W = (13, 3, -16, 1, 4, 5, 12, 0)
NORMAL = (1, -1, -1, 1, 1, 1, -1, -1)
MARKERS = [(1, 1, -1, 1, -1, 1, 1, 1), (2, 0, 0, 0, 0, 0, 2, 0),
           (2, 0, 0, 0, 2, 0, 0, 0), (2, 0, -2, 0, 0, 0, 0, 0)]


def bridge(x):
    inner = dot(NORMAL, x)
    assert inner % 4 == 0
    u = [a - n * (inner // 4) for a, n in zip(x, NORMAL, strict=True)]
    return (-u[2], -u[3], -u[6], u[5], u[7], u[0], u[1], -u[4])


def main():
    roots = doubled_roots()
    assert len(roots) == 240 and {bridge(r) for r in roots} == roots
    assert bridge(V) == W
    points = {tuple(s*a for a in t) + V[3:] for v in (V, W)
              for t in permutations(v[:3]) for s in (-1, 1)}
    assert len(points) == 24 and all(sum(p[:3]) == 0 and dot(p, p) == 620 for p in points)
    base_scores = Counter(dot(r, V) for r in roots)
    assert all(Counter(dot(r, p) for r in roots) == base_scores for p in points)

    # Each marked root is uniquely identified once the earlier markers are fixed.
    fixed = [V]
    for marker in MARKERS:
        key = [dot(marker, a) for a in fixed]
        assert [r for r in roots if [dot(r, a) for a in fixed] == key] == [marker]
        fixed.append(marker)
    assert len({tuple(dot(r, a) for a in fixed) for r in roots}) == len(roots)

    directions = set()
    for r in roots:
        a, b = r[0]-r[2], r[1]-r[2]
        if a or b:
            scale = gcd(a, b) * (1 if a > 0 or (a == 0 and b > 0) else -1)
            directions.add((a//scale, b//scale))
    assert len(directions) == 6
    print("24 plane points, squared norm 620, 240 permuted roots, six directions.")
    print("Four forced roots distinguish every root, so the base stabilizer is trivial.")


if __name__ == "__main__":
    main()
