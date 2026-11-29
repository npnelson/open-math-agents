"""Compare complete band envelopes, including ties, with the three-cofactor theorem."""
from itertools import accumulate, combinations
from math import lcm
from pathlib import Path
from runpy import run_path


earlier = run_path(str(Path(__file__).resolve().parents[1] / "erdos101-first-miss-formula/experiment.py"))
geometry = earlier["previous"]
switches = list(earlier["switches"](40))


def band(p):
    m, old, threshold = next(row for row in switches if p <= row[2])
    return m, old, lcm(old, m), lcm(old, m + 1), threshold


def rank_lines(p, m, cofactors):
    """T(s) is the maximum of j*s plus the sum of the largest j intercepts."""
    best = {}
    for h in cofactors:
        gains = [p * (m + 1 - d) - h // d for d in range(1, m + 2) if h % d == 0]
        for j, intercept in enumerate(accumulate(sorted(gains, reverse=True)), 1):
            if j not in best or intercept > best[j][0]:
                best[j] = (intercept, {h})
            elif intercept == best[j][0]:
                best[j][1].add(h)
    return best


def at(lines, s):
    value = max(j * s + c for j, (c, _) in lines.items())
    assert value > 0
    return value, set().union(*(hs for j, (c, hs) in lines.items() if j * s + c == value))


def cuts(p, lines):
    points = {0, p}
    for (i, (a, _)), (j, (b, _)) in combinations(lines.items(), 2):
        floor = (b - a) // (i - j)
        points.update(t for t in (floor - 1, floor, floor + 1) if 0 <= t <= p)
    return points


def piece_starts(p, lines):
    last = None
    changes = []
    for s in sorted(cuts(p, lines)):
        _, current = at(lines, s)
        if current != last:
            changes.append((s, sorted(current)))
            last = current
    return changes


def check(p):
    m, old, first, second, threshold = band(p)
    all_divisors = geometry["lcm_divisors"](m + 1)
    full = rank_lines(p, m, all_divisors)
    reduced = rank_lines(p, m, {old, first, second})
    points = cuts(p, full) | cuts(p, reduced)
    delays = None
    if second != old:
        delays = threshold - p, second // (m + 1) + sum((second - old) // d for d in range(1, m))
        points.update(s for d in delays for s in (d - 1, d, d + 1) if 0 <= s <= p)
    for s in points:
        expected, winners = at(full, s)
        assert (expected, winners) == at(reduced, s), (p, m, s, winners)
        if delays:
            dx, dy = delays
            predicted = set()
            if s <= min(dx, dy):
                predicted.add(old)
            if dx <= min(s, dy):
                predicted.add(first)
            if dy <= min(s, dx):
                predicted.add(second)
            assert winners == predicted, (p, m, s, winners, predicted)
    return m, delays, reduced


def main():
    probes = [p for p in range(5, 5000) if earlier["prime"](p)]
    large = [1_000_003, 1_100_009, 1_000_000_007, 1_000_000_000_039]
    assert all(earlier["prime"](p) for p in large)
    direct = {5, 7, 11, 17, 113, 157, 163, 211, 773, 787, 941, 947, 1009}
    records = {}
    offsets = 0
    for p in [*probes, *large]:
        m, delays, reduced = check(p)
        if p in direct:
            data = geometry["reference_band"](p, m + 1)
            assert all(at(reduced, s) == row for s, row in enumerate(data))
            offsets += len(data)
        if p in {113, 163, 211, 787, 941, 1009, *large}:
            records[p] = m, delays, piece_starts(p, reduced)
    for p, m, old in [(2, 2, 1), (3, 3, 2)]:
        data = geometry["reference_band"](p, m + 1)
        assert all(winners == {old} for _, winners in data)
        offsets += len(data)
    print(f"Entire bands checked for {len(probes)} small primes and {len(large)} large primes.")
    print(f"Direct unordered factor-pair check at {offsets} offsets across {len(direct) + 2} primes.")
    for p, (m, delays, records_p) in records.items():
        print(f"p={p}, m={m}, delays={delays}, winning sets from offset: {records_p}")


if __name__ == "__main__":
    main()
