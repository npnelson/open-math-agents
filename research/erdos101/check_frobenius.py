"""Exhaust all secants and check both anchor lines in GF(16) and GF(256)."""

from collections import defaultdict
from itertools import combinations
from math import isqrt


def check(modulus):
    q = 1 << (modulus.bit_length() - 1)

    def multiply(x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= modulus
        return value

    def power(x, n):
        value = 1
        while n:
            if n & 1:
                value = multiply(value, x)
            x = multiply(x, x)
            n >>= 1
        return value

    assert all(power(x, q - 1) == 1 for x in range(1, q))
    subfield = {x for x in range(q) if power(x, isqrt(q)) == x}
    theta = next(x for x in range(q) if x not in subfield)
    anchors = subfield | {multiply(theta, x) for x in subfield}
    lines = defaultdict(set)
    for x, y in combinations(range(q), 2):
        slope = power(x ^ y, 3)
        intercept = power(x, 4) ^ multiply(slope, x)
        assert power(y, 4) ^ multiply(slope, y) == intercept
        lines[slope, intercept].update((x, y))
    assert len(anchors) == 2 * isqrt(q) - 1
    assert len(lines) == q * (q - 1) // 12
    assert all(len(xs) == 4 for xs in lines.values())
    generated = defaultdict(int)
    for xs in lines.values():
        if len(xs & anchors) >= 2:
            for x in xs - anchors:
                generated[x] += 1
    assert all(generated[x] >= 2 for x in set(range(q)) - anchors)
    print(q, len(anchors), len(lines), min(generated.values()))


if __name__ == "__main__":
    print("points anchors four-point-lines minimum-anchor-secants-per-nonanchor")
    check(0b10011)       # X^4 + X + 1
    check(0b100011011)   # X^8 + X^4 + X^3 + X + 1
