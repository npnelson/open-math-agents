"""Verify the one-label extension criterion for a complete binary doubling cycle."""

from collections import Counter
from itertools import combinations
from math import gcd

from check_pivots import direct_loss
from search import Modulus, direct_valid


def extension_valid(k, step, x):
    """Use the orbit step*2^i in Z/(step*(2^k-1)), with x outside its subgroup."""
    q = 2**k - 1
    modulus = q*step
    if x % step == 0:
        raise ValueError("the extra label must lie outside the cycle subgroup")
    order = step // gcd(x, step)
    w = (order*x // step) % q
    return w.bit_count() < order and k*x % modulus != 0


def check_extensions():
    counts = Counter()
    for k in range(3, 8):
        for step in range(2, 8):
            modulus = step*(2**k - 1)
            cycle = tuple(step*2**i for i in range(k))
            observed = {next(x for x in labels if x not in cycle)
                        for labels in Modulus(modulus).extensions(cycle)}
            for x in range(modulus):
                if x % step == 0:
                    continue
                expected = extension_valid(k, step, x)
                assert (x in observed) == expected
                labels = tuple(sorted((*cycle, x)))
                if k <= 5:
                    assert direct_valid(labels, modulus) == expected
                counts["extensions"] += 1
                if not expected:
                    continue
                order = step // gcd(step, x)
                mixed = [direct_loss(labels, modulus, a, x) for a in cycle if 4*(x-a) % modulus]
                denominator = 2**(k-1)
                if order == 2:
                    assert min(mixed)*2 >= denominator
                    assert min(direct_loss(labels, modulus, a, b) for a,b in combinations(labels, 2)
                               if 4*(a-b) % modulus)*2 == denominator
                elif order == 3:
                    assert 8*min(mixed) <= 3*denominator
                else:
                    assert max(mixed) == 0
                counts["valid"] += 1
    return counts


def check_isolated_label():
    for n in range(4, 13):
        k = n-1
        q = 2**k - 1
        modulus = 2*q
        labels = tuple(sorted((q, *(2**i for i in range(1, k+1)))))
        if n % 2:
            assert n*q % modulus == sum(labels) % modulus
            continue
        assert direct_valid(labels, modulus)
        scores = [direct_loss(labels, modulus, a, b) for a, b in combinations(labels, 2)
                  if 4*(a-b) % modulus]
        assert 2*min(scores) == 2**(n-2)


def two_outsider_patterns():
    patterns = set()
    for index in range(4, 11):
        def mixed(u, v):
            return any(k*u % index in (0, v, -v % index) for k in (2, 3))
        for u, v in combinations(range(1, index), 2):
            if gcd(index, u, v) > 1 or len({0, u, v, (u+v) % index}) < 4:
                continue
            if not mixed(u, v) or not mixed(v, u):
                continue
            if all(x % index for x in (4*(v-u), 2*(u-v), 3*u-2*v, 2*u-3*v)):
                continue
            pair = min(tuple(sorted((a*u % index, a*v % index)))
                       for a in range(1, index) if gcd(a, index) == 1)
            patterns.add((index, pair))
    return sorted(patterns)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    print(check_extensions())
    check_isolated_label()
    print("Isolated-label parity and sharpness checks passed through size 12.")
    print("Necessary two-outsider quotient patterns:", two_outsider_patterns())
