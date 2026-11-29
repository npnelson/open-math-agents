"""Evaluate the complementary sumset bounds on a set without doubled differences."""

from itertools import combinations
from math import comb

from search import direct_valid


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def intersection(n, t, two_faces):
    """Bound equal t-subset shifts with at most two_faces two-for-two exchanges."""
    if t < 2:
        return 0
    two = 6 * choose(n-4, t-2)
    larger = max((choose(2*r, r) * choose(n-2*r, t-r) for r in range(3, t+1)), default=0)
    return larger + two_faces * max(two-larger, 0) // 6


def layer(n, k):
    t = k-2
    singles = n * choose(n, t)
    doubles = (choose(n, 2)-1) * intersection(n, t, 2) + intersection(n, t, 3)
    union = max(-((doubles-q*singles) // choose(q+1, 2)) for q in range(1, n+1))
    return choose(n, k) + union


def lower_bound(n):
    k = n//2
    return layer(n, k) + layer(n, n-k) - choose(n, k)


def check_actual_layers():
    labels = tuple(3**i for i in range(9))
    for modulus in (59050, 59051):
        assert direct_valid(labels, modulus)
        differences = {(a-b) % modulus for a in labels for b in labels if a != b}
        assert differences.isdisjoint({2*d % modulus for d in differences})
        for k, expected_size, expected_overlap in ((4, 429, 1), (5, 797, 5)):
            terms = {sum(p) % modulus for p in combinations(labels, k-2)}
            squarefree = {sum(p) % modulus for p in combinations(labels, k)}
            sets = [{(2*z+x) % modulus for x in terms} for z in labels]
            repeated = set.union(*sets)
            assert repeated.isdisjoint(squarefree)
            assert len(repeated) + len(squarefree) == expected_size >= layer(9, k)
            assert max(len(x & y) for x, y in combinations(sets, 2)) == expected_overlap
            assert expected_overlap <= intersection(9, k-2, 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the range checks execute.")
    for n in range(9, 42):
        lower = lower_bound(n)
        threshold = 11 * 2**(n-4)
        print(n, lower, threshold, lower >= threshold)
        assert (lower >= threshold) == (n <= 40)
    check_actual_layers()
