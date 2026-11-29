"""Exact finite tests for uniform coprime comparisons between two parabola shifts."""
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations
from math import gcd, isqrt


@cache
def divisors(k):
    small = [d for d in range(1, isqrt(k) + 1) if k % d == 0]
    return tuple(small + [k // d for d in reversed(small) if d != k // d])


def strict_gaps(k):
    return sorted(d + k // d for d in divisors(k) if d < k // d)


def costs(k, t):
    return sorted(t.numerator * d + t.denominator * (k // d) for d in divisors(k))


def prefix_wins(target, source):
    return len(target) >= len(source) and all(
        a <= b for a, b in zip(accumulate(target), accumulate(source))
    )


@cache
def knots(h):
    return sorted({Fraction(0), Fraction(1)} | {
        Fraction(h, a * b) for a, b in combinations(divisors(h), 2) if h <= a * b
    })


def directional(h, k):
    return all(prefix_wins(costs(h, t), costs(k, t)) for t in knots(h))


def base(h, k):
    return prefix_wins(strict_gaps(h), strict_gaps(k))


def score(gaps, n):
    return sum(max(0, n - g) for g in gaps)


def four_lines(k, n):
    # A four-point line must be a secant of each parabola. Every secant is
    # determined by its integer slope and intercept; vertical lines meet at most two points.
    lower = {(i + j, -i * j) for i, j in combinations(range(n), 2)}
    return {(slope, intercept + k) for slope, intercept in lower} & lower


def first_bad_size(target, source):
    # A difference is affine between consecutive gaps. Check successive left endpoints
    # and solve for its first strictly positive integer value on each segment.
    breaks = sorted({0, *target, *source})
    for i, n in enumerate(breaks):
        delta = score(source, n) - score(target, n)
        if delta > 0:
            return n
        slope = sum(g <= n for g in source) - sum(g <= n for g in target)
        if slope > 0:
            candidate = n + (-delta) // slope + 1
            if i + 1 == len(breaks) or candidate <= breaks[i + 1]:
                return candidate
    return None


def prime_power_slices(h, k):
    # Every noncentral slice in a power of p has coordinate ratio p^j, j>=1.
    # Every such slope occurs (take multiplier p^j). This tests all slices,
    # which is sufficient for domination on prime powers when the base also wins.
    cutoff = max(h, k)
    slopes = {Fraction(0), Fraction(1, cutoff + 1)}
    for p in range(2, cutoff + 1):
        if len(divisors(p)) != 2 or gcd(p, h * k) != 1:
            continue
        power = p
        while power <= cutoff:
            slopes.add(Fraction(1, power))
            power *= p
    return all(prefix_wins(costs(h, t), costs(k, t)) for t in slopes)


def main():
    first_prime_barrier = None
    first_base_failure = None
    wins = 0
    bound = 80
    for k in range(2, bound + 1):
        for h in range(1, k):
            d = directional(h, k)
            b = base(h, k)
            wins += b and d
            if first_base_failure is None and d and not b:
                first_base_failure = (h, k)
            if first_prime_barrier is None and b and not d and prime_power_slices(h, k):
                first_prime_barrier = (h, k)
            # Independent score test using BOTH arrangements, every midpoint, and
            # every height interval, including the infinite tail.
            all_knots = sorted(set(knots(h)) | set(knots(k)))
            directions = all_knots + [(x + y) / 2 for x, y in zip(all_knots, all_knots[1:])]
            assert d == all(first_bad_size(costs(h, t), costs(k, t)) is None for t in directions)
            assert b == (first_bad_size(strict_gaps(h), strict_gaps(k)) is None)
    print(f"Uniform comparisons: {wins} of {bound * (bound - 1) // 2} pairs 1 <= h < k <= {bound}")
    print("First base failure despite every directional comparison:", first_base_failure)
    print("First pair passing base and all prime-power slice tests but failing uniformity:", first_prime_barrier)
    assert first_prime_barrier == (20, 21)

    # Direct geometric factor enumeration, independent of the prefix and rational-direction tests.
    for m in range(1, 254):
        if gcd(m, 420) != 1:
            continue
        gaps = [strict_gaps(m * k) for k in (20, 21)]
        n = first_bad_size(*gaps)
        if n is not None:
            print(f"First reversal for (20,21): m={m}, n={n}, counts={[score(g, n) for g in gaps]}")
            assert (m, n) == (253, 147)
            break
    else:
        raise AssertionError("Expected a reversal")
    assert four_lines(253 * 20, 147) == set()
    assert four_lines(253 * 21, 147) == {(146, 0)}
    assert [len(four_lines(k, 15)) for k in (36, 40)] == [2, 3]
    print("Direct secant enumeration confirmed both geometric witnesses.")
    t = Fraction(2, 5)
    n = first_bad_size(costs(20, t), costs(21, t))
    print(f"Directional witness: (u,v,n)=(2,5,{n}), scores={[score(costs(k,t),n) for k in (20,21)]}")


if __name__ == "__main__":
    main()
