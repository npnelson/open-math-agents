"""Exact phase-separation and matching diagnostics for the OEIS A003003 witnesses.

Run with Python 3 and the path to the original a003003_1.txt attachment.
"""

import re
import sys
from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path


def triple_edges(points):
    support = set(points)
    assert len(support) == len(points)
    edges = {}
    for x in points:
        for y in points:
            d = y - x
            if d > 0 and x + 2 * d in support:
                assert x + 3 * d not in support
                edge = (1 << x) | (1 << y) | (1 << (x + 2 * d))
                edges.setdefault(d, []).append(edge)
    return edges


def best_separation(steps):
    # At a positive maximum, a rising and a falling affine piece meet.
    # These pieces can come from the same step, giving a half-integer peak.
    best = Fraction(0)
    for q in range(2, 2 * max(steps) + 1):
        for p in range(1, q // 2 + 1):
            if gcd(p, q) == 1:
                dist = min(min(p * d % q, -p * d % q) for d in steps)
                best = max(best, Fraction(dist, q))
    return best


def packing_reaches(edges, target):
    @cache
    def search(remaining, need):
        if need == 0:
            return True
        if len(remaining) < need:
            return False
        used = 0
        picked = 0
        for edge in remaining:
            if used & edge == 0:
                used |= edge
                picked += 1
                if picked == need:
                    return True
        first, *rest = remaining
        return search(tuple(e for e in rest if not (e & first)), need - 1) or search(tuple(rest), need)

    return search(tuple(edges), target)


def least_resonant_matching(edges, m):
    # A minimum occurs at an endpoint. The strict inequality drops boundary
    # edges there, and the family is constant in each open complementary arc.
    endpoints = {Fraction(0), Fraction(1, 2)}
    q = 8 * m
    for d in edges:
        for j in range(d // 2 + 2):
            for sign in (-1, 1):
                p = q * j + sign
                if 0 <= 2 * p <= q * d:
                    endpoints.add(Fraction(p, q * d))
    spectra = {}
    for phase in sorted(endpoints):
        p, den = phase.as_integer_ratio()
        selected = tuple(d for d in edges if q * min(p*d % den, -p*d % den) < den)
        spectra.setdefault(selected, phase)
    def cost(selected):
        return sum(len(edges[d]) for d in selected)
    limit = None
    witness = None
    for selected in sorted(spectra, key=cost):
        active = [edge for d in selected for edge in edges[d]]
        if limit is None:
            limit = len(active) + 1
        if packing_reaches(active, limit):
            continue
        while limit > 0 and not packing_reaches(active, limit - 1):
            limit -= 1
        limit -= 1
        witness = spectra[selected]
        if limit == 0:
            break
    return limit, witness


def main(path):
    rows = {}
    for line in Path(path).read_text().splitlines():
        match = re.fullmatch(r"a\((\d+)\)=(\d+) from \{([\d, ]+)\}", line.strip())
        if match:
            n, size = map(int, match.groups()[:2])
            points = [int(p) for p in match[3].split(",")]
            assert len(points) == size and 1 <= min(points) and max(points) <= n
            rows[n] = (points, triple_edges(points))
    assert set(rows) == set(range(5, 143))
    print("N |A| |D| separation minimum_matching@phase (m=1,2,4,8)")
    for n in (30, 60, 90, 120, 142):
        points, edges = rows[n]
        diagnostics = [least_resonant_matching(edges, m) for m in (1, 2, 4, 8)]
        print(n, len(points), len(edges), best_separation(edges),
              *(f"{count}@{phase}" for count, phase in diagnostics))


if __name__ == "__main__":
    main(sys.argv[1])
