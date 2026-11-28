"""Exhaust the finite exterior pencils of the integer interval on y = x^3."""

from collections import Counter
from itertools import combinations
from math import gcd, isqrt


def interval_trisecants(radius):
    lines = []
    for a, b in combinations(range(-radius, radius + 1), 2):
        c = -a - b
        if b < c <= radius:
            slope = a * a + a * b + b * b
            intercept = -a * b * (a + b)
            assert all(x**3 == slope * x + intercept for x in (a, b, c))
            lines.append((slope, intercept))
    assert len(set(lines)) == len(lines)
    return lines


def pair_multiplicities(lines):
    # Meet y = mx + b and y = kx + d in primitive coordinates (X,Y,Z).
    pairs = Counter()
    for (m, b), (k, d) in combinations(lines, 2):
        x, y, z = d - b, m * d - k * b, m - k
        if not z or y * z**2 == x**3:
            continue
        unit = gcd(gcd(x, y), z) * (1 if z > 0 else -1)
        pairs[x // unit, y // unit, z // unit] += 1
    return pairs


def pencil_size(pair_count):
    size = (1 + isqrt(1 + 8 * pair_count)) // 2
    assert size * (size - 1) // 2 == pair_count
    return size


if __name__ == "__main__":
    for radius in (6, 12, 24, 36):
        lines = interval_trisecants(radius)
        counts = pair_multiplicities(lines)
        best = max(counts, key=counts.get)
        x, y, z = best
        size = pencil_size(counts[best])
        assert sum(y == m*x + b*z for m, b in lines) == size
        print(f"radius={radius} points={2*radius+1} trisecants={len(lines)} "
              f"max_finite_exterior_pencil={size} witness={best}")
