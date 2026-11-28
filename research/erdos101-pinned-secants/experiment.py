"""Count genuine secants through a point between affine images of roots of unity."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from runpy import run_path


# Same integer cyclotomic polynomial and finite-field filter as the two-ring study.
arithmetic = run_path(str(Path(__file__).resolve().parents[1] /
                          "erdos101-concentric" / "experiment.py"))


@dataclass(frozen=True)
class Vector:
    terms: tuple
    value: int
    conjugate: int
    exact: tuple


class Coordinates:
    def __init__(self, order):
        self.order = order
        self.powers = arithmetic["powers_of_root"](order)
        self.prime, root = arithmetic["modular_root"](order)
        self.residues = [pow(root, i, self.prime) for i in range(order)]

    def vertices(self, n, center, direct, inverse, pin):
        """Vectors from the pin to c + a*exp(it) + b*exp(-it)."""
        assert self.order % n == 0
        result = []
        for k in range(n):
            terms = Counter()
            for exponent, (x, y) in (
                (0, (center[0] - pin[0], center[1] - pin[1])),
                (k * (self.order // n), direct), (-k * (self.order // n), inverse)
            ):
                terms[exponent % self.order] += x
                terms[(exponent + self.order // 4) % self.order] += y
            terms = tuple((e, c) for e, c in terms.items() if c)
            value = sum(c * self.residues[e] for e, c in terms) % self.prime
            conj = sum(c * self.residues[-e] for e, c in terms) % self.prime
            exact = self.reduce(terms)
            if any(exact):
                result.append(Vector(terms, value, conj, exact))
        return result

    def reduce(self, terms):
        coefficients = [0] * len(self.powers[0])
        for e, c in terms:
            for i, weight in enumerate(self.powers[e]):
                coefficients[i] += c * weight
        return tuple(coefficients)

    def collinear(self, a, b):
        # a*conj(b) - conj(a)*b vanishes iff the real determinant vanishes.
        if (a.value * b.conjugate - a.conjugate * b.value) % self.prime:
            return False
        terms = Counter()
        for e, c in a.terms:
            for f, d in b.terms:
                terms[(e-f) % self.order] += c*d
                terms[(f-e) % self.order] -= c*d
        return not any(self.reduce((e, c) for e, c in terms.items() if c))


@cache
def coordinates(order):
    return Coordinates(order)


def count(a, b, pin):
    grid = coordinates(lcm(a[0], b[0], 4))
    va, vb = grid.vertices(*a, pin), grid.vertices(*b, pin)
    # The exact coordinate vectors exclude a shared endpoint even when its
    # parameter differs between the two frames.
    pairs = 0
    lines = []
    for u in va:
        partners = sum(u.exact != v.exact and grid.collinear(u, v) for v in vb)
        pairs += partners
        if partners and all(not grid.collinear(u, old) for old in lines):
            lines.append(u)
    return pairs, len(lines)


def circle(n, center=(0, 0), radius=1):
    return n, center, (radius, 0), (0, 0)


def main():
    n = 97
    cases = [
        ("common center", circle(n), circle(n, radius=3), (0, 0)),
        ("positive scaling center", circle(194, radius=3), circle(194, (24, 0), 6), (-24, 0)),
        ("negative scaling center", circle(194, radius=3), circle(194, (24, 0), 6), (8, 0)),
        ("angle doubling", circle(n), circle(n, (1, 0)), (0, 0)),
        ("common ellipse point", circle(n), (n, (1, 1), (0, 1), (0, 0)), (1, 0)),
        ("same vertices off center", circle(n), circle(n), (11, 7)),
        ("pin on first circle only", circle(n), circle(n, (8, 5), 2), (1, 0)),
        ("perturbed scaling center", circle(194, radius=3), circle(194, (24, 0), 6), (-24, 1)),
        ("mixed skew ellipses", (24, (0, 0), (3, 1), (1, -1)),
         (30, (3, 2), (2, 1), (0, 1)), (6, 8)),
    ]
    for i, (name, a, b, pin) in enumerate(cases):
        pairs, lines = count(a, b, pin)
        assert lines <= pairs
        if i < 5:
            assert lines > 88, (name, pairs, lines)
        else:
            assert pairs <= 88, (name, pairs)
        if name == "mixed skew ellipses":
            assert lines >= 1
        print(f"{name:28}  {pairs:4} ordered pairs  {lines:3} distinct lines")

    # An independent check of the determinant filter: on two sheared squares,
    # compare every tested pin against ordinary Cartesian integer arithmetic.
    a = 4, (1, 2), (2, 1), (0, 1)
    b = 4, (2, -1), (3, 0), (1, 1)
    va = [(3, 4), (1, 4), (-1, 0), (1, 0)]
    vb = [(6, 0), (3, 1), (-2, -2), (1, -3)]
    for x in range(-3, 5):
        for y in range(-3, 5):
            expected = sum((ax-x)*(by-y) == (ay-y)*(bx-x)
                           for ax, ay in va for bx, by in vb
                           if len({(x, y), (ax, ay), (bx, by)}) == 3)
            assert count(a, b, (x, y))[0] == expected, (x, y)
    print("64 integer-coordinate controls passed")

    # Count all four-point lines directly on four translated squares.
    vertices = [(x+7*j, y+3*j, j) for j in range(4)
                for x, y in ((1, 0), (0, 1), (-1, 0), (0, -1))]
    lines = {}
    for p, q in combinations(vertices, 2):
        a, b = p[1]-q[1], q[0]-p[0]
        c = -a*p[0]-b*p[1]
        scale = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            scale = -scale
        key = a//scale, b//scale, c//scale
        lines.setdefault(key, set()).update((p, q))
    assert max(map(len, lines.values())) == 4
    rainbow = sum(len({v[2] for v in line}) == 4 for line in lines.values())
    assert rainbow >= 4
    print(f"four translated squares: {rainbow} rainbow lines; maximum occupancy 4")


if __name__ == "__main__":
    main()
