"""Four-point lines on (x,x²) and (x,x²+k), for 0 <= x < n."""

from array import array
from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt, prod


def direct(n, k):
    points = sorted({(x, x*x+h) for h in (0, k) for x in range(n)})
    lines = Counter()
    for (x, y), (u, v) in combinations(points, 2):
        a, b = v-y, x-u
        g = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            g = -g
        a, b = a//g, b//g
        lines[a, b, -a*x-b*y] += 1
    assert max(lines.values(), default=0) <= 6
    return {line for line, pairs in lines.items() if pairs == 6}


def factor_lines(n, k):
    lines = set()
    for a in range(1, isqrt(k)+1):
        b, rem = divmod(k, a)
        if rem or a >= b:
            continue
        for x in range(n-a-b):
            slope = 2*x+a+b
            lines.add((slope, -1, -x*(x+a+b)))
    return lines


def all_shifts(n):
    # Every contributing product has factors a<b with a+b<n.
    counts = array("Q", [0]) * ((max(n-1, 0)**2)//4 + 1)
    for a in range(1, n//2):
        for b in range(a+1, n-a):
            counts[a*b] += n-a-b
    return counts


def main():
    checked = 0
    for n in range(0, 19):
        counts = all_shifts(n)
        for k in range(1, len(counts)+4):
            actual = direct(n, k)
            assert actual == factor_lines(n, k)
            assert len(actual) == (counts[k] if k < len(counts) else 0)
            checked += 1
        assert not direct(n, 0)
    print(f"{checked} complete line-set comparisons; all zero shifts checked separately")
    for n in (16, 32, 64, 128, 256, 512, 1024, 2048):
        counts = all_shifts(n)
        maximum = max(counts)
        winners = [k for k, count in enumerate(counts) if count == maximum]
        print(f"n={n:4}  max={maximum:6}  shifts={winners}")

    # Equal-size prime splits. No loop over the potentially enormous point set.
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    for t in (4, 8, 12, 16):
        factors = primes[:t]
        k = prod(factors)
        # Product of the largest half bounds every factor in an equal-size split.
        n = 4*prod(factors[t//2:])
        pairs = {(min(a,k//a), max(a,k//a)) for subset in combinations(factors,t//2)
                 for a in [prod(subset)]}
        assert len(pairs) == comb(t,t//2)//2
        certified = sum(n-a-b for a,b in pairs)
        assert all(2*(a+b) <= n for a,b in pairs)
        print(f"t={t:2}  n={n}  k={k}  equal-split lower bound={certified}")


if __name__ == "__main__":
    main()
