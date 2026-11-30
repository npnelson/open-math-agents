"""Check the finite face estimates and the six-label translate packing."""

from itertools import combinations, permutations, product

from check_pivots import direct_loss
from search import Modulus, direct_valid
from six_pivots import has_triple


def crosses(p, q):
    u, v = p
    w, z = q
    return bool(u & z and v & w) and (u.bit_count() != v.bit_count() or (u, v) != (z, w))


def internal_families(n, seeds, allowed):
    """List all subfamilies, including those that admit a further internal face."""
    masks = range(1, 1 << n)
    options = [(u, v) for u in masks for v in masks if not u & v and allowed(u, v)
               and all(crosses((u, v), seed) for seed in seeds)]

    def visit(family, remaining):
        yield family
        for i, f in enumerate(remaining):
            yield from visit((*family, f), [g for g in remaining[i+1:] if crosses(f, g)])

    yield from visit(seeds, options)


def score(n, family, mode):
    """Four times the upper bound on the charge, summed over core assignments."""
    total = 0
    for mask in range(1 << n):
        hit = next(((u, v) for u, v in family if mask & u == u and not mask & v), None)
        if hit is not None:
            u, v = hit
            total += 8 if u.bit_count() == v.bit_count() else 4
        elif all(mask & v and ~mask & u for u, v in family):
            if mode == "mixed":
                heavy = mask & 1 and all(~mask & u & ~1 for u, _ in family)
                total += 4 if heavy else 2
            elif mode == "one":
                total += 4 if mask.bit_count() == 2 else 3
            else:
                total += 4
    return total


def four_bit_tables():
    for mode, bound in (("mixed", 32), ("one", 40)):
        def allowed(u, v):
            r, s = u.bit_count(), v.bit_count()
            if mode == "one":
                return abs(r-s) == 1
            return (r == s == 2 and u & 1) or (r == s+1 and u & 1) or s == r+1

        scores = [score(4, family, mode)
                  for family in internal_families(4, ((3, 12),), allowed)]
        assert max(scores) == bound
        print(f"{mode}: {len(scores)} families, upper bound {bound}/64")


def two_heavy_table():
    first = (3, 12)
    seen = set()
    for n in (4, 5, 6):
        pairs = [m for m in range(1 << n) if m.bit_count() == 2]
        for u, v in product(pairs, repeat=2):
            if u & v or (15 | u | v) != (1 << n) - 1 or not crosses(first, (u, v)):
                continue
            # Sorting the membership columns identifies exactly the relabelings.
            key = tuple(sorted(tuple(((w >> i) & 1) - ((z >> i) & 1)
                                     for w, z in (first, (u, v))) for i in range(n)))
            if key in seen:
                continue
            seen.add(key)
            families = internal_families(n, (first, (u, v)),
                                         lambda w, z: w.bit_count() == z.bit_count() >= 2)
            scores = [score(n, f, "two") for f in families]
            assert 8 * max(scores) <= 5 * 4 * (1 << n)
            print(f"two: {n} bits, second {(u, v)}, {len(scores)} families, "
                  f"upper bound {max(scores)//4}/{1 << n}")
    assert len(seen) == 6


def packing():
    coins = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (2, 1, 0), (0, 0, 1), (4, 0, 1))
    bands = (((-1, 1), (-1, 5), (2, 6)),
             ((-1, 3), (-1, 6), (2, 6)),
             ((-1, 5), (0, 6), (4, 6)))
    points = [(x, y, z) for y, row in enumerate(bands) for z, (lo, hi) in zip((-1, 0, 1), row)
              for x in range(lo, hi+1)]
    assert len(set(points)) == 50
    costs = {(0, 0, 0): 0}
    frontier = set(costs)
    for length in range(1, 14):
        frontier = {tuple(a+b for a, b in zip(v, c)) for v in frontier for c in coins} - costs.keys()
        costs.update(dict.fromkeys(frontier, length))
    center = tuple(map(sum, zip(*coins)))
    worst = 0
    for left, right in combinations(points, 2):
        diff = tuple(a-b for a, b in zip(left, right))
        plus = tuple(a+b for a, b in zip(center, diff))
        minus = tuple(a-b for a, b in zip(center, diff))
        worst = max(worst, costs[plus] + costs[minus])
    assert worst <= 13
    print(f"packing: 50 offsets, 1225 differences checked, largest cost sum {worst}")

    dx1, dx2, dx3 = (2, 0, -2), (2, -2, -1), (4, 2, -2)
    for shift, expected in ((dx1, (7, 7)), (dx2, (6, 8)), (dx3, (7, 7))):
        plus = tuple(a+b for a, b in zip(center, shift))
        minus = tuple(a-b for a, b in zip(center, shift))
        assert (costs[plus], costs[minus]) == expected

    # Each row is an inclusive x interval at a fixed y,z and a forbidden shift.
    matching = ((0, 3, 0, 2, dx3), (4, 5, 0, 2, dx1), (0, 5, 1, 2, dx1),
                (0, 1, 2, 2, dx1), (2, 5, 2, 2, dx2), (0, 3, 2, 1, dx2))
    endpoints = []
    for lo, hi, y, z, (dx, dy, dz) in matching:
        for x in range(lo, hi+1):
            endpoints.extend(((x, y, z), (x+dx, y+dy, z+dz)))
    box = set(product(range(8), range(3), range(3)))
    assert len(endpoints) == len(set(endpoints)) == 44
    assert set(endpoints) <= box and len(box) - len(endpoints)//2 == len(points)
    print("packing ceiling: 22 disjoint forbidden pairs in 72 points, maximum 50")


def controls():
    binary = tuple(2**i for i in range(7))
    assert direct_valid(binary, 127)
    for labels, best in [(binary, 16), *((s, 0) for s in combinations(binary, 6))]:
        assert min(direct_loss(labels, 127, a, b) for a, b in combinations(labels, 2)) == best
    # An arbitrarily extendible exchange chain already has a bad initial pair at size six.
    base = 512
    labels = (0, 1, base, base+2, base**2, base**2+4)
    modulus = base**3
    assert direct_valid(labels, modulus)
    assert direct_loss(labels, modulus, 0, 1) == 10
    assert direct_loss(labels, modulus, 0, base**2) == 0
    print("Direct validity, loss, and seven one-label deletion controls passed.")


def check_mixed_pairs():
    checked = 0
    for size, low, high in ((3, 4, 16), (4, 8, 32), (5, 16, 45), (6, 60, 64)):
        for modulus in range(low, high+1):
            for labels in Modulus(modulus).orbits(size):
                if has_triple(labels, modulus):
                    continue
                for a, b, x, y in permutations(labels, 4):
                    if (y-x-2*(b-a)) % modulus or 4*(x-a) % modulus == 0:
                        continue
                    forced = (y+2*(x-a)) % modulus
                    if forced in set(labels) - {a, x, y}:
                        continue
                    assert 2*direct_loss(labels, modulus, a, x) <= 2**(size-2)
                    checked += 1
    assert checked == 326
    print(f"Direct mixed-pair check: {checked} admissible pivots missing the forced target.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificates are checked.")
    four_bit_tables()
    two_heavy_table()
    packing()
    controls()
    check_mixed_pairs()
