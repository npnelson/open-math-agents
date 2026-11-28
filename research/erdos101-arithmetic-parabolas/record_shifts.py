"""Test whether a divisor-count record can maximize the line count at every n."""

from itertools import accumulate
from math import prod

from experiment import all_shifts


def compressed(limit):
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    assert prod(primes) > limit

    def visit(k, exponents, maximum):
        yield k, exponents
        p = primes[len(exponents)]
        for e in range(1, maximum+1):
            k *= p
            if k > limit:
                break
            yield from visit(k, exponents + (e,), e)

    return primes, sorted(visit(1, (), limit.bit_length()))


def envelope(table):
    """(first integer n, slope, cost, shift) for the upper envelope of j*n-cost."""
    hull = []
    for slope, (cost, shift) in sorted(table.items()):
        while hull:
            start, old_slope, old_cost, _ = hull[-1]
            delta = slope-old_slope
            first = (cost-old_cost+delta-1)//delta
            if first > start:
                break
            hull.pop()
        hull.append((first if hull else 0, slope, cost, shift))
    return hull


def main():
    maximum = 1_000_000
    primes, candidates = compressed(maximum**2//4)
    all_costs = {0: (0, 1)}
    record_costs = all_costs.copy()
    record = 0
    for k, es in candidates:
        tau = prod(e+1 for e in es)
        new_record = tau > record
        record = max(tau, record)
        divisors = [1]
        for p, e in zip(primes, es):
            divisors = [d*p**i for d in divisors for i in range(e+1)]
        gaps = sorted(d+k//d for d in divisors if d*d<k and d+k//d<maximum)
        for j, cost in enumerate(accumulate(gaps), 1):
            for table in ((all_costs, record_costs) if new_record else (all_costs,)):
                if j not in table or cost < table[j][0]:
                    table[j] = cost, k
    all_hull, record_hull = envelope(all_costs), envelope(record_costs)
    i = j = 0
    for n in range(4, maximum+1):
        while i+1 < len(all_hull) and all_hull[i+1][0] <= n:
            i += 1
        while j+1 < len(record_hull) and record_hull[j+1][0] <= n:
            j += 1
        total = n*all_hull[i][1]-all_hull[i][2]
        record_total = n*record_hull[j][1]-record_hull[j][2]
        assert total == record_total, (n, all_hull[i], record_hull[j])
        if n <= 128 or n in (256, 512, 1024, 2048):
            assert total == max(all_shifts(n))
    print(f"{len(candidates)} compressed shifts; a divisor record maximizes for every 4 <= n <= {maximum}")
    print(f"at n={maximum}: {total} lines, maximizing record shift {record_hull[j][3]}")


if __name__ == "__main__":
    main()
