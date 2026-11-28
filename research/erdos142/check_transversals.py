"""Exact finite checks for the transversal matching proof, using only the standard library."""

from collections import Counter
from fractions import Fraction
from itertools import product


def rectangle(rows, columns, bins, alpha):
    dimension = rows * columns
    weights = [5**i for i in range(dimension)]
    degrees = Counter()
    covered = set()
    edge_count = 0
    for transversal in product(range(columns), repeat=rows):
        axes = [i * columns + j for i, j in enumerate(transversal)]
        seen = {}
        for bits in product(range(2), repeat=rows):
            number = sum(weights[i] * bit for i, bit in zip(axes, bits))
            cell = int(bins * ((alpha * number) % 1))
            if cell in seen:
                first, last = sorted((number, seen[cell]))
                break
            seen[cell] = number
        else:
            raise AssertionError("missing phase collision")
        phase = (alpha * (last - first)) % 1
        assert first < last and min(phase, 1 - phase) < Fraction(1, bins)
        free_axes = sorted(set(range(dimension)).difference(axes))
        for digits in product(range(3), repeat=len(free_axes)):
            offset = sum(weights[i] * d for i, d in zip(free_axes, digits))
            edge = (offset + 2 * first, offset + first + last, offset + 2 * last)
            degrees.update(edge)
            edge_count += 1
            if covered.isdisjoint(edge):
                covered.update(edge)
    assert edge_count == columns**rows * 3 ** (dimension - rows)
    energy = sum(d * d for d in degrees.values())
    moment = Fraction(energy, edge_count**2)
    upper = Fraction(9, 3**dimension) * (1 + Fraction(2, columns)) ** rows
    assert moment <= upper
    assert len(covered) * moment >= 1
    return edge_count, len(covered) // 3, moment


if __name__ == "__main__":
    for rotation in (Fraction(0), Fraction(1, 8), Fraction(-3, 17), Fraction(65, 2688)):
        edges, matching, moment = rectangle(4, 2, 8, rotation)
        print(f"alpha={rotation}   labelled edges={edges}   greedy triples={matching}"
              f"   pair moment={moment}")
