"""Exact six-label searches in Q/Z. See SixLabels.md for the coverage proof."""

import argparse
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from multiprocessing import Pool
from pathlib import Path

from check_pivots import direct_loss
from search import Modulus, direct_valid, return_profile


N = 6
PAIRS = list(combinations(range(N), 2))


def short_faces(a, b):
    """Return the equation and total mask charge for each short return."""
    exterior = set(range(N)) - {a, b}
    for length, other in [(2, 2), (2, 3), (3, 2)]:
        for old_size in range(5):
            new_size = length + old_size - other
            if new_size < 0 or old_size + new_size > 4:
                continue
            if old_size == new_size == 0:
                continue  # A heavy empty swap requires 2g=0, hence 4g=0.
            for old in combinations(sorted(exterior), old_size):
                for new in combinations(sorted(exterior - set(old)), new_size):
                    row = [0] * N
                    row[a], row[b] = other, -length
                    for i in old:
                        row[i] = -1
                    for i in new:
                        row[i] = 1
                    yield tuple(row), (6-length-other) * 2**(4-old_size-new_size)


FACES = {pair: list(short_faces(*pair)) for pair in PAIRS}


def dot(left, right):
    return (left[0]*right[0] + left[1]*right[1] + left[2]*right[2]
            + left[3]*right[3] + left[4]*right[4] + left[5]*right[5])


def solve_row(offset, modulus, basis, row, dot_product=dot):
    """Intersect an affine torus with one equation of nonzero free slope."""
    columns = list(basis)
    slopes = [dot_product(row, col) for col in columns]
    pivot = min((i for i, c in enumerate(slopes) if c), key=lambda i: abs(slopes[i]))
    columns[0], columns[pivot] = columns[pivot], columns[0]
    slopes[0], slopes[pivot] = slopes[pivot], slopes[0]
    for i in range(1, len(columns)):
        while slopes[i]:
            q = slopes[0] // slopes[i]
            columns[0], columns[i] = columns[i], tuple(x-q*y for x, y in zip(columns[0], columns[i]))
            slopes[0], slopes[i] = slopes[i], slopes[0]-q*slopes[i]
    if slopes[0] < 0:
        slopes[0] = -slopes[0]
        columns[0] = tuple(-x for x in columns[0])
    d = slopes[0]
    rhs = -dot_product(row, offset)
    denominator = modulus*d
    for k in range(d):
        numerator = rhs + k*modulus
        point = tuple((d*x + numerator*y) % denominator for x, y in zip(offset, columns[0]))
        common = gcd(denominator, *point)
        yield tuple(x//common for x in point), denominator//common, columns[1:]


def has_triple(labels, modulus):
    values = set(labels)
    return any((3*b-2*a) % modulus in values - {a, b}
               for a in labels for b in labels if a != b)


def face_score(labels, modulus, pair):
    return sum(charge for row, charge in FACES[pair] if dot(row, labels) % modulus == 0)


def unit_basis():
    return [tuple(int(i == j) for i in range(N)) for j in range(1, N)]


RIVALS = [tuple(word.count(i)-1 for i in range(N))
          for word in combinations_with_replacement(range(N), N) if len(set(word)) < N]
TORSION = {(a, b): tuple(4*((i == b)-(i == a)) for i in range(N)) for a, b in PAIRS}


@lru_cache(maxsize=1024)
def geometry(basis):
    # A single integer per label encodes its tuple of free coefficients.
    # Each relation has coefficient absolute sum <= 10, so distinct digits
    # cannot cancel across places even for signed entries.
    base = 2 + 12*max(abs(x) for col in basis for x in col)
    free = [0]*N
    for col in basis:
        free = [x*base + y for x, y in zip(free, col)]
    permanent = [r for r in RIVALS if dot(r, free) == 0]
    lo, hi = min(free), max(free)
    assert lo < hi
    pairs = []
    for a, b in PAIRS:
        if len(basis) > 1 and {free[a], free[b]} != {lo, hi}:
            continue
        rows = [TORSION[a, b], *(r for r, _ in FACES[a, b])]
        fixed = [r for r in rows if dot(r, free) == 0]
        moving = [(r, dot(r, basis[0])) for r in rows if dot(r, free) != 0]
        pairs.append((fixed, moving))
    if len(basis) == 1:
        pairs.sort(key=lambda pair: sum(abs(slope) for _, slope in pair[1]))
    return permanent, pairs


def line_roots(offset, modulus, constraints):
    """Intersect the necessary finite root sets for pairs on the last line."""
    remaining = None
    for fixed, moving in constraints:
        if any(dot(row, offset) % modulus == 0 for row in fixed):
            continue
        equations = {(abs(slope), (-dot(row, offset) if slope > 0 else dot(row, offset)) % modulus)
                     for row, slope in moving}
        roots = set()
        for slope, rhs in equations:
            den = modulus*slope
            for v in range(rhs, den, modulus):
                common = gcd(v, den)
                roots.add((v//common, den//common))
        remaining = roots if remaining is None else remaining & roots
        if len(remaining) <= 6:
            break  # The point test checks all fifteen pairs.
    return remaining or ()


FIRST_ROWS = [(2,-2,-1,1,0,0), (2,-2,-1,-1,1,1), (2,-3,1,0,0,0), (2,-3,-1,1,1,0)]


def positive_case(first_row):
    """Find all positive primitive orbits covered by the given first equation."""
    counters = Counter()
    positives = set()
    tested = set()

    def point(offset, modulus):
        if modulus < 32:
            return
        labels = tuple(sorted(offset))
        if len(set(labels)) < N:
            return
        occupied = 1
        limit = (1 << modulus)-1
        for label in labels[1:]:
            shift = ((occupied << label) & limit) | (occupied >> (modulus-label))
            if shift & occupied:
                return
            occupied |= shift
        key = modulus, labels
        if key in tested:
            return
        tested.add(key)
        if any(dot(TORSION[p], labels) % modulus and
               all(dot(row, labels) % modulus for row, _ in FACES[p]) for p in PAIRS):
            return
        if not any(dot(r, labels) % modulus == 0 for r in RIVALS):
            positives.add(key)

    def visit(offset, modulus, basis):
        counters[len(basis)] += 1
        permanent, constraints = geometry(tuple(basis))
        if any(dot(r, offset) % modulus == 0 for r in permanent):
            return
        if len(basis) == 1:
            roots = line_roots(offset, modulus, constraints)
            counters[0] += len(roots)
            for v, den in roots:
                common = gcd(modulus, den)
                m = modulus*(den//common)
                pt = tuple((x*(den//common) + y*v*(modulus//common)) % m
                           for x, y in zip(offset, basis[0]))
                g = gcd(m, *pt)
                point(tuple(x//g for x in pt), m//g)
            return
        for fixed, moving in constraints:
            if any(dot(r, offset) % modulus == 0 for r in fixed):
                continue
            for row, _ in moving:
                for state in solve_row(offset, modulus, basis, row):
                    visit(*state)
            return
        # All extreme pairs have permanent short hits. Three equal free
        # coordinates at each extreme would force a rival in the 3-torsion.

    for state in solve_row((0,)*N, 1, unit_basis(), first_row):
        visit(*state)

    canonical = []
    while positives:
        m, labels = positives.pop()
        images = {(m, tuple(sorted(u*(x-a) % m for x in labels)))
                  for u in range(1, m) if gcd(u, m) == 1 for a in labels}
        canonical.append(min(images))
        positives.difference_update(images)
    return sorted(canonical), counters


def positive_orbits(workers):
    if workers == 1:
        cases = [positive_case(row) for row in FIRST_ROWS]
    else:
        with Pool(workers) as pool:
            cases = pool.map(positive_case, FIRST_ROWS)
    orbits = set()
    nodes = Counter()
    for found, counts in cases:
        orbits.update(found)
        nodes.update(counts)
    return sorted(orbits), nodes


def check_grid():
    """Direct finite grids test the torus splitter, including torsion and offsets."""
    from fractions import Fraction

    basis = [(0, 1, 0, 2, -1, 3), (0, 0, 1, 1, 2, -2)]

    def grid(offset, modulus, columns, size):
        points = set()
        for parameters in product(range(size), repeat=len(columns)):
            point = []
            for i, x in enumerate(offset):
                shift = sum(col[i]*v for col, v in zip(columns, parameters))
                point.append((Fraction(x, modulus) + Fraction(shift, size)) % 1)
            points.add(tuple(point))
        return points

    witnesses = 0
    for offset, m in [((0,)*N, 1), ((0, 2, 1, 0, 1, 1), 5)]:
        for size in [4, 6, 10]:
            universe = grid(offset, m, basis, size)
            for row in [TORSION[1, 2], (2,-3,-1,1,1,0), (0, 0, 0, 2, -2, 0)]:
                expected = {pt for pt in universe if dot(row, pt) % 1 == 0}
                got = set()
                for origin, den, cols in solve_row(offset, m, basis, row):
                    piece = grid(origin, den, cols, size)
                    assert all(dot(row, pt) % 1 == 0 for pt in piece)
                    got |= piece & universe
                assert got == expected
                witnesses += len(expected)
    assert witnesses > 0
    # The binary example has half-loss at its best pair. Follow lines
    # through it, including a 3+3 projection, using direct first returns.
    anchor = (0, 1, 3, 7, 15, 31)
    for direction in [(0, 1, 2, -1, 3, 4), (0, 0, 0, 1, 1, 1)]:
        _, constraints = geometry((direction,))
        roots = set(line_roots(anchor, 63, constraints))
        assert (0, 1) in roots
        for k in range(14):
            time = Fraction(k, 14)
            m = 63 * time.denominator
            labels = tuple((x*time.denominator + y*time.numerator*63) % m
                           for x, y in zip(anchor, direction))
            if len(set(labels)) != N or not direct_valid(tuple(sorted(labels)), m):
                continue
            if all(direct_loss(labels, m, labels[a], labels[b]) > 0
                   for a, b in PAIRS if 4*(labels[a]-labels[b]) % m):
                assert (time.numerator, time.denominator) in roots


def check_orbits(orbits):
    """Recount each ledger entry by validity and first-return oracles."""
    histogram = Counter()
    details = []
    for m, labels in orbits:
        assert gcd(m, *labels) == 1 and direct_valid(labels, m)
        assert m <= 1182 and (m % 2 == 0 or m <= 418)
        scores = []
        for a, b in PAIRS:
            if not 4*(labels[b]-labels[a]) % m:
                continue
            profile = return_profile(labels, m, labels[a], labels[b])
            score = sum(max(0, 6-l-h)*k for (l, h), k in profile.items())
            assert score == direct_loss(labels, m, labels[a], labels[b])
            assert score == direct_loss(labels, m, labels[b], labels[a])
            assert score == face_score(labels, m, (a, b))
            scores.append(score)
        best = min(scores)
        assert best > 0
        triple = has_triple(labels, m)
        histogram[best, triple] += 1
        details.append((m, best, triple, labels))

    return histogram, details


def search_modulus(m):
    """Build all valid sets by extension at a fixed modulus, independently of torus equations."""
    found = set()
    valid = 0
    for labels in Modulus(m).orbits(N):
        if gcd(m, *labels) != 1:
            continue
        valid += 1
        if all(direct_loss(labels, m, labels[a], labels[b]) > 0
               for a, b in PAIRS if 4*(labels[b]-labels[a]) % m):
            found.add((m, labels))
    return valid, found


def check_interval(orbits, workers):
    moduli = range(32, max(m for m, _ in orbits) + 1)
    if workers == 1:
        results = list(map(search_modulus, moduli))
    else:
        with Pool(workers) as pool:
            results = pool.map(search_modulus, moduli, chunksize=1)
    assert set().union(*(found for _, found in results)) == set(orbits)
    return sum(valid for valid, _ in results)


def read_ledger():
    path = Path(__file__).with_name("six_positive.tsv")
    with path.open(encoding="utf8", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    return [(int(row["modulus"]), int(row["minimum_loss_numerator"]),
             tuple(int(row[f"x{i}"]) for i in range(N))) for row in rows]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all verification assertions execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print every canonical positive-loss orbit")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4,
                        help="number of independent cases to process at once (default 4)")
    parser.add_argument("--check-ledger", action="store_true",
                        help="verify the saved orbits and their whole modulus interval without the torus search")
    args = parser.parse_args()
    check_grid()
    ledger = read_ledger()
    orbits = [(m, labels) for m, _, labels in ledger]
    if not args.check_ledger:
        computed, nodes = positive_orbits(args.workers)
        assert computed == orbits
        print("Torus nodes by free dimension:", sorted(nodes.items()), flush=True)
    histogram, details = check_orbits(orbits)
    assert [(m, best, labels) for m, best, _, labels in details] == ledger
    assert histogram == {(2, True): 168, (8, True): 5}
    checked = check_interval(orbits, args.workers)
    print("Positive-loss orbits:", len(orbits))
    print("Minimum loss numerator and triple presence:", sorted(histogram.items()))
    print("Largest generated modulus:", max(m for m, labels in orbits))
    print("Independent modulus search agreed on the full ledger after checking", checked, "primitive valid orbits.")
    if args.list:
        for m, best, triple, labels in details:
            print(m, best, triple, *labels)
