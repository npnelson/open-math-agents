"""Exact maximizers over every shift divisible by p and every size in a finite band."""
from collections import defaultdict
from itertools import accumulate, combinations
from math import isqrt, lcm


def reference_band(p, t):
    """Compute the whole upper envelope from unordered factor pairs of the shifts."""
    upper = (t + 1) * p
    gaps = defaultdict(list)
    for x in range(p, upper, p):
        for y in range(1, upper - x):
            if x == y or (y % p == 0 and y < x):
                continue
            gaps[(x // p) * y].append(x + y)

    # At size n, each shift gives the maximum of lines j*n - prefix[j].
    # For each slope j keep every cofactor with the smallest intercept cost.
    by_rank = {}
    for h, values in gaps.items():
        for j, total in enumerate(accumulate(sorted(values)), 1):
            if j not in by_rank or total < by_rank[j][0]:
                by_rank[j] = (total, {h})
            elif total == by_rank[j][0]:
                by_rank[j][1].add(h)
    band = []
    for n in range(p * t, upper + 1):
        maximum = max(j * n - total for j, (total, _) in by_rank.items())
        assert maximum > 0
        winners = set().union(*(hs for j, (total, hs) in by_rank.items() if j * n - total == maximum))
        band.append((maximum, winners))
    return band


def parameters(t):
    old = lcm(*range(1, t))
    new = lcm(old, t)
    old_cost = sum(old // d for d in range(1, t))
    threshold = new // t + sum((new - old) // d for d in range(1, t))
    return old, new, old_cost, threshold


def secants(k, n):
    # Independent geometric check with no factorization.
    lower = {(a + b, -a * b) for a, b in combinations(range(n), 2)}
    return sum((slope, intercept + k) in lower for slope, intercept in lower)


def lcm_divisors(b):
    divisors = [1]
    for prime in range(2, b + 1):
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        powers = [1]
        while powers[-1] * prime <= b:
            powers.append(powers[-1] * prime)
        divisors = [d * q for d in divisors for q in powers]
    return divisors


def reduced_endpoint(p, b):
    # For p>b every positive maximizer divides L_b. Its exact score uses each
    # p-bearing factor exactly once, and only d<=b can contribute at the endpoint.
    assert b < p
    scores = {}
    for h in lcm_divisors(b):
        scores[h] = sum(max(0, (b + 1 - d) * p - h // d)
                        for d in range(1, b + 1) if h % d == 0)
    best = max(scores.values())
    return best, {h for h, value in scores.items() if value == best}


def main():
    tested = 0
    bands = 0
    for p, top in [(17, 5), (67, 6), (211, 7), (1009, 8), (2017, 10)]:
        for t in range(2, top + 1):
            old, new, old_cost, switch = parameters(t)
            if p <= max(new, old_cost):
                continue
            data = reference_band(p, t)
            for s, (value, actual) in enumerate(data):
                n = t * p + s
                expected = {old} if old == new or s < switch else {new} if s > switch else {old, new}
                assert actual == expected, (p, t, s, actual, expected)
                old_value = sum(n - p * d - old // d for d in range(1, t))
                if old % t == 0:
                    old_value += max(0, s - old // t)
                new_value = sum(n - p * d - new // d for d in range(1, t)) + max(0, s - new // t)
                assert value == max(old_value, new_value)
            assert data[0] == reduced_endpoint(p, t - 1)
            tested += len(data)
            bands += 1
            if p == 1009:
                event = f"switch at {switch}" if old != new and switch <= p else "no switch inside band"
                print(f"p={p}, t={t}, cofactors {old}/{new}, {event}")
    print(f"Checked every size and every cofactor in {bands} bands ({tested} band/offset pairs).")

    # The prime must be sufficiently large relative to the band.
    val, winners = reference_band(5, 4)[0]
    assert (val, winners) == (22, {2})
    assert [secants(5 * h, 20) for h in (6, 12, 2)] == [19, 8, 22]
    print("At p=5, n=20, cofactor 2 beats both band LCMs 6 and 12.")

    # A surviving cofactor already fails to be a divisor record at t=8.
    tau = lambda k: sum(2 - (d * d == k) for d in range(1, isqrt(k) + 1) if k % d == 0)
    assert parameters(8)[0] == 420 and tau(360) == tau(420) == 24
    assert reference_band(2017, 8)[0][1] == {420}
    print("At p=2017, n=16136, cofactor 420 is the unique winner.")

    for p in [17, 67, 211, 1009, 2017, 1_000_003, 1_000_000_007, 1_000_000_000_039]:
        assert all(p % d for d in range(2, isqrt(p) + 1))
        for b in range(1, min(p, 51)):
            current = lcm(*range(1, b + 1))
            if (b + 1) * current < p:
                continue
            _, winners = reduced_endpoint(p, b)
            if winners != {current}:
                print(f"First miss for p={p}: b={b}, L_b={current}, winners={sorted(winners)}")
                break
        else:
            raise AssertionError("First miss outside the prescribed experimental range")


if __name__ == "__main__":
    main()
