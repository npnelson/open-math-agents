"""Exact pinned incidences for independently projected regular polygons."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import lcm
from pathlib import Path
from runpy import run_path


arithmetic = run_path(str(Path(__file__).resolve().parents[1] /
                          "erdos101-concentric" / "experiment.py"))
identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
projection = ((1, 1, 0), (0, 3, 0), (0, 1, 1))
chart = ((1, 0, 0), (0, 1, 0), (0, 1, 2))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def apply(matrix, point):
    return tuple(dot(row, point) for row in matrix)


def compose(left, right):
    columns = tuple(zip(*right))
    return tuple(tuple(dot(row, col) for col in columns) for row in left)


@cache
def field(order):
    return (*arithmetic["modular_root"](order), arithmetic["powers_of_root"](order))


def vertices(n, transform, order):
    prime, root, _ = field(order)
    result = []
    for j in range(n):
        k = j * (order // n)
        # Homogeneous coordinates (2 cos, 2 sin, 2), with i = root^(order/4).
        terms = [(k, (1, 0, 0)), (-k, (1, 0, 0)), (k+order//4, (0, -1, 0)),
                 (-k+order//4, (0, 1, 0)), (0, (0, 0, 2))]
        terms = [(e % order, apply(transform, v)) for e, v in terms]
        residue = tuple(sum(pow(root, e, prime)*v[i] for e, v in terms) % prime
                        for i in range(3))
        result.append((residue, terms))
    return result


def vanishes(coeffs, powers):
    return all(sum(c * powers[e][j] for e, c in coeffs.items() if c) == 0
               for j in range(len(powers[0])))


def exact_cross(a, b, order):
    components = [Counter() for _ in range(3)]
    for e, v in a:
        for f, w in b:
            for component, c in zip(components, cross(v, w)):
                component[(e+f) % order] += c
    return components


def equal_to_pin(vertex, pin, order):
    prime, _, powers = field(order)
    residue, terms = vertex
    if any(x % prime for x in cross(residue, pin)):
        return False
    return all(vanishes(c, powers) for c in exact_cross(terms, [(0, pin)], order))


def secants(n, a, m, b, pin):
    """Return all ordered, pairwise-distinct-endpoint index pairs at a real pin."""
    order = lcm(n, m, 4)
    prime, _, powers = field(order)
    left = [(j, v) for j, v in enumerate(vertices(n, a, order)) if not equal_to_pin(v, pin, order)]
    right = [(k, v) for k, v in enumerate(vertices(m, b, order)) if not equal_to_pin(v, pin, order)]
    pairs = set()
    for j, (u, aterms) in left:
        for k, (v, bterms) in right:
            line = cross(u, v)
            if dot(line, pin) % prime:
                continue
            components = exact_cross(aterms, bterms, order)
            if not any(c % prime for c in line) and all(vanishes(c, powers) for c in components):
                continue
            det = Counter()
            for weight, component in zip(pin, components):
                for e, c in component.items():
                    det[e] += weight*c
            if vanishes(det, powers):
                pairs.add((j, k))
    return pairs


def main():
    n = 97
    for pin, orientation in [((1, 2, 1), 1), ((1, 4, 1), -1)]:
        pairs = secants(n, identity, n, projection, pin)
        # y=0 is the fixed axis. Of the odd-order vertices only j=0 lies on it.
        expected = {(j, orientation*j % n) for j in range(1, n)}
        assert expected <= pairs
        changed = secants(n, chart, n, compose(chart, projection), apply(chart, pin))
        assert pairs == changed
        print(f"pin {pin}: {len(pairs)} pairs, including all {len(expected)} predicted")
    for pin in [(2, 2, 1), (2, 4, 1), (0, 1, 0), (0, 0, 1)]:
        pairs = secants(n, identity, n, projection, pin)
        print(f"control {pin}: {len(pairs)} pairs")
        assert len(pairs) <= 88

    shear = ((1, 1, 0), (0, 1, 0), (0, 0, 1))
    side_chart = ((1, 0, 0), (0, 1, 0), (1, 0, 2))
    horizontal = (1, 0, 0)
    pairs = secants(n, side_chart, n, compose(side_chart, shear), apply(side_chart, horizontal))
    assert {(j, j) for j in range(1, n)} <= pairs
    print(f"same horizon, different marked pairs: {len(pairs)} pairs at a finite horizon pin")

    translation_scale = ((2, 0, 8), (0, 2, 0), (0, 0, 1))
    scaled = compose(chart, translation_scale)
    pairs = secants(n, chart, n, scaled, apply(chart, (-8, 0, 1)))
    assert {(j, j) for j in range(n)} <= pairs
    control = secants(n, chart, n, scaled, apply(chart, (-8, 1, 1)))
    assert len(control) <= 66
    print(f"same marked pair: {len(pairs)} pairs at scaling center, {len(control)} after displacement")

    # Independent integer coordinates check finite pins, ideal pins and coincident points.
    square = [(1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1)]
    other = [apply(projection, v) for v in square]
    for pin in [(x, y, 1) for x in range(-2, 4) for y in range(-2, 5)] + [(0, 1, 0), (1, 0, 0)]:
        expected = {(j, k) for j, a in enumerate(square) for k, b in enumerate(other)
                    if any(cross(pin, a)) and any(cross(pin, b)) and any(cross(a, b))
                    and dot(pin, cross(a, b)) == 0}
        assert secants(4, identity, 4, projection, pin) == expected
    print("44 integer-coordinate controls passed")

    # Chords jk have direction (-sin(pi*(j+k)/n), cos(pi*(j+k)/n)).
    # After chart the ideal points of these directions lie on the affine line y=1.
    n = 193
    classes = defaultdict(list)
    for j, k in combinations(range(n), 2):
        classes[(j+k) % n].append((j, k))
    assert len(classes) == n and {len(chords) for chords in classes.values()} == {(n-1)//2}
    # s=0 is the vertical direction, sent by chart to (0:1:1).
    actual = secants(n, chart, n, chart, (0, 1, 1))
    assert actual == {(a, b) for j, k in classes[0] for a, b in ((j, k), (k, j))}
    print(f"{n} finite horizon pins, each with {(n-1)//2} distinct chords")


if __name__ == "__main__":
    main()
