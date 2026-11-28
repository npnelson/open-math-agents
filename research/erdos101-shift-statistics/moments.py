"""Exact autocorrelations of the geometric four-point-line counts."""

from itertools import islice
from math import comb, gcd, log, pi
from pathlib import Path
from runpy import run_path


previous = Path(__file__).resolve().parents[1] / "erdos101-arithmetic-parabolas"
all_shifts = run_path(str(previous / "experiment.py"))["all_shifts"]


def correlation(counts, h):
    return sum(a*b for a, b in zip(counts, islice(counts, h, None)))


def direct_determinants(n):
    """Independent expansion over all pairs of strictly ordered factors."""
    pairs = [(a*b, n-a-b) for a in range(1, n) for b in range(a+1, n-a)]
    out = {}
    for k, w in pairs:
        for j, v in pairs:
            if j >= k:
                out[j-k] = out.get(j-k, 0) + w*v
    return out


def primitive_energy(n):
    """Ordered second moment, enumerating reduced ratios instead of products."""
    total = 0
    for u in range(1, n):
        for v in range(1, n):
            if gcd(u, v) != 1:
                continue
            for g in range(1, (n-1)//max(u, v)+1):
                for s in range(1, (n-1)//max(u, v)+1):
                    total += max(n-g*u-s*v, 0)*max(n-g*v-s*u, 0)
    return total


def main():
    for n in range(1, 35):
        counts = all_shifts(n)
        assert 2*sum(counts) == comb(n, 3) - (n-1)**2//4
        determinants = direct_determinants(n)
        for h in range(len(counts)+2):
            assert correlation(counts, h) == determinants.get(h, 0)
        ordered = [2*v for v in counts]
        for a in range(1, (n-1)//2+1):
            ordered[a*a] += n-2*a
        assert sum(v*v for v in ordered) == primitive_energy(n)
    print("All offsets and reduced-ratio energies agree for 1 <= n <= 34.")
    print("n,first_moment,C0,C1,C2,C6,C30,C210,dyadic_slope")
    last = None
    for n in (64, 128, 256, 512, 1024, 2048):
        counts = all_shifts(n)
        assert 2*sum(counts) == comb(n, 3) - (n-1)**2//4
        row = [correlation(counts, h) for h in (0, 1, 2, 6, 30, 210)]
        scaled = row[0]/n**4
        slope = "" if last is None else f"{(scaled-last)/log(2):.9f}"
        print(n, sum(counts), *row, slope, sep=",")
        last = scaled
    print(f"Analytic leading coefficient: {(4*log(2)-1)/(4*pi*pi):.9f}")


if __name__ == "__main__":
    main()
