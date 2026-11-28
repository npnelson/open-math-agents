"""Search for a nonrecord shift beating the whole record envelope."""

from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import isqrt, prod
from pathlib import Path
from runpy import run_path
import sys


previous = Path(__file__).resolve().parents[1] / "erdos101-arithmetic-parabolas"
sys.path.insert(0, str(previous))
envelope = run_path(str(previous / "record_shifts.py"))["envelope"]
sys.path.pop(0)
primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)


def candidates(limit):
    assert prod(primes) > limit

    def visit(k, es, max_exp):
        yield k, es
        p = primes[len(es)]
        for e in range(1, max_exp+1):
            k *= p
            if k > limit:
                break
            yield from visit(k, es+(e,), e)

    record = 0
    for k, es in sorted(visit(1, (), limit.bit_length())):
        tau = prod(e+1 for e in es)
        yield k, es, tau, tau > record
        record = max(record, tau)


def gaps(k, es, stop):
    divisors = [1]
    for p, e in zip(primes, es):
        powers = [p**i for i in range(e+1)]
        divisors = [d*q for q in powers for d in divisors]
    return sorted(d+k//d for d in divisors if d*d<k and d+k//d<=stop)


def add_profile(table, k, g, lo):
    start = bisect_left(g, lo)
    for j, cost in enumerate(accumulate(g[start:], initial=sum(g[:start])), start):
        if j not in table or cost < table[j][0]:
            table[j] = (cost, k)


def value(hull, starts, n):
    _, j, cost, k = hull[bisect_right(starts,n)-1]
    return j*n-cost, k


def band_envelopes(lo, hi):
    if not 1 <= lo <= hi:
        raise ValueError("expected 1 <= lo <= hi")
    pool = list(candidates(hi*hi//4))
    records = [c for c in pool if c[3]]
    floor = 0
    for k, es, tau, _ in reversed(records):
        if tau*lo <= 2*floor:
            break
        if 4*k < lo*lo:
            floor = max(floor,sum(lo-g for g in gaps(k,es,lo)))
    tables = [{0:(0,1)}, {0:(0,1)}]
    tested = 0
    for k, es, tau, record in pool:
        if (tau//2)*(hi-isqrt(4*k))*lo < floor*hi:
            continue
        tested += 1
        g = gaps(k,es,hi)
        add_profile(tables[0], k, g, lo)
        if record:
            add_profile(tables[1], k, g, lo)
    return envelope(tables[0]), envelope(tables[1]), len(pool), tested


def search(lo, hi):
    all_hull, rec_hull, pool_size, tested = band_envelopes(lo, hi)
    full, rec = ([x[0] for x in hull] for hull in (all_hull,rec_hull))
    # Difference is affine between successive knots. Include both integer ends.
    knots = sorted({lo,hi} | {n for s in full+rec for n in (s-1,s) if lo<=n<=hi})
    for n in knots:
        v,k = value(all_hull,full,n)
        h,r = value(rec_hull,rec,n)
        if v>h:
            return n,k,v,r,h,pool_size,tested
    return lo,hi,pool_size,tested


if __name__ == "__main__":
    print(search(int(sys.argv[1]),int(sys.argv[2])))
