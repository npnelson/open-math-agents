"""Enumerate every pair crossing, including the optional three-wire pencil."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb


NORMALS = ((1, 0), (0, 1), (1, 1), (1, -1))
VERTICAL, HORIZONTAL, PLUS, MINUS = range(4)


def enumerate_blocks(wires, keep_triple):
    blocks = defaultdict(set)
    for (d, k), (e, l) in combinations(wires, 2):
        a, b = NORMALS[d]
        c, f = NORMALS[e]
        determinant = a * f - b * c
        if determinant:
            x = Fraction(k * f - b * l, determinant)
            y = Fraction(a * l - k * c, determinant)
            vertex = ("grid", x, y)
        elif keep_triple and d == VERTICAL and {k, l} <= {-1, 0, 1}:
            vertex = ("pencil",)
        else:
            vertex = ("split", d, k, l)
        blocks[vertex].update(((d, k), (e, l)))
    return blocks


def check(h, keep_triple):
    radius = 2 * h**2
    wires = [(d, k) for d in range(4) for k in range(-radius, radius + 1)]
    anchors = {w for w in wires if abs(w[1]) <= h or w[1] % h == 0}
    blocks = enumerate_blocks(wires, keep_triple)
    histogram = Counter(map(len, blocks.values()))
    anchored = Counter(
        wire for members in blocks.values() if len(members & anchors) >= 2
        for wire in members - anchors
    )
    assert sum(comb(k, 2) * v for k, v in histogram.items()) == comb(len(wires), 2)
    assert max(histogram) == 4
    assert histogram[4] == 1 + 2 * radius * (radius + 1)
    assert all(anchored[w] >= 2 for w in set(wires) - anchors)
    if keep_triple and h >= 2:
        assert blocks["pencil",] == {(VERTICAL, k) for k in (-1, 0, 1)}
        for j in (-1, 0, 1):
            for sign in (-1, 1):
                for x, y in [(sign, j-1), (2*sign, j), (sign, j+1), (0, j-2), (0, j+2)]:
                    assert blocks["grid", x, y] == {
                        (VERTICAL, x), (HORIZONTAL, y), (PLUS, x+y), (MINUS, x-y)
                    }
    return len(wires), len(anchors), histogram[4]


if __name__ == "__main__":
    print("h  wires  anchors  four-way crossings")
    for h in range(1, 6):
        ordinary = check(h, False)
        assert ordinary == check(h, True)
        print(h, *ordinary, sep="  ")
