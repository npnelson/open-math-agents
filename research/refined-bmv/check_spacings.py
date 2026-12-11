"""Exact finite checks for the cyclic spacing laws in the research note."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial


def gaps(points, period):
    """Root distinct grid points at label zero."""
    assert len(set(points)) == len(points)
    positions = sorted((x - points[0]) % period for x in points)
    return tuple(b - a for a, b in zip(positions, positions[1:] + [period]))


def check():
    cases = orders = samples = 0
    for n in range(1, 8):
        for k in range(2, 6):
            # For a uniform formal word, delete the unmarked slots. The k
            # distinct marked slots are in increasing order in each subset.
            for m in range(k, 7):
                counts = Counter()
                for word in combinations(range(n + m), m):
                    preceding = [pos - j for j, pos in enumerate(word)]
                    for marked in combinations(range(m), k):
                        # Preserve the actual order of tied slots. Reducing
                        # coordinates modulo n first would lose the wrap gap.
                        p = [preceding[j] for j in marked]
                        d = tuple(b - a for a, b in zip(p, p[1:] + [p[0] + n]))
                        for root in range(k):
                            counts[d[root:] + d[:root]] += 1
                ways = comb(n + m, m) * comb(m, k) * k
                assert sum(counts.values()) == ways
                assert len(counts) == comb(n + k - 1, k - 1)
                assert len(set(counts.values())) == 1
                assert all(min(v) >= 0 and sum(v) == n for v in counts)
                zero = sum(min(v) == 0 for v in counts)
                assert zero * (n + k - 1) <= len(counts) * k * (k - 1)
                orders += ways
                cases += 1

            # Independent grid points conditioned on distinct cells.
            if n >= k:
                counts = Counter(gaps(q, n) for q in permutations(range(n), k))
                assert len(counts) == comb(n - 1, k - 1)
                assert set(counts.values()) == {n * factorial(k - 1)}
                assert all(min(v) > 0 and sum(v) == n for v in counts)

            # Independently check the law for two tags, including same-slot
            # collisions. Tag zero fixes the starting position on the circle.
            if k == 2:
                for m in range(1, 7):
                    hist = Counter()
                    for word in combinations(range(n + m), m):
                        preceding = [pos - j for j, pos in enumerate(word)]
                        for a, b in product(preceding, repeat=2):
                            hist[(b - a) % n] += 1
                    total = comb(n + m, m) * m * m
                    assert sum(hist.values()) == total
                    for j in range(n):
                        # The two endpoints coincide on the circle.
                        mass = (m - 1) * (1 + (j == 0)) + (n + 1) * (j == 0)
                        assert hist[j] * m * (n + 1) == total * mass
                    samples += total
    print(f"Passed {cases} distinct-slot laws, {orders} rooted orders, "
          f"{samples} two-tag samples, and the conditional grid laws.")


if __name__ == "__main__":
    check()
