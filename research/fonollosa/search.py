"""Exact affine-orbit search for Fonollosa's unique multiset-sum problem."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import gcd


def competitor(labels, modulus):
    """Return the first rival in lexicographic order, or None for a valid set."""
    target = sum(labels) % modulus
    return next((m for m in combinations_with_replacement(labels, len(labels))
                 if m != labels and sum(m) % modulus == target), None)


def direct_valid(labels, modulus):
    return competitor(labels, modulus) is None


def return_profile(labels, modulus, pivot, other):
    """Lengths at the two pivots for every first return of the remaining cube."""
    g = (other - pivot) % modulus
    if pivot == other or pivot not in labels or other not in labels:
        raise ValueError("select two distinct labels from the set")
    sizes = {0: 0}
    for a in labels:
        if a == pivot or a == other:
            continue
        shifted = {(x+a-pivot) % modulus: k+1 for x, k in sizes.items()}
        if sizes.keys() & shifted.keys():
            raise ValueError("the remaining subset sums collide")
        sizes.update(shifted)
    profile = Counter()
    for x, k in sizes.items():
        ell = 1
        y = (x+g) % modulus
        while y not in sizes:
            ell += 1
            y = (y+g) % modulus
        profile[ell, ell+k-sizes[y]] += 1
    return profile


class Modulus:
    def __init__(self, modulus):
        if modulus < 1:
            raise ValueError("modulus must be positive")
        self.n = modulus
        self.mask = (1 << modulus) - 1
        self.divisors = [gcd(d, modulus) for d in range(modulus)]
        self.normalizers = defaultdict(list)
        for u in range(1, modulus):
            if gcd(u, modulus) == 1:
                for d in range(1, modulus):
                    if u * d % modulus == self.divisors[d]:
                        self.normalizers[d].append(u)

    def canonical(self, labels):
        if len(labels) == 1:
            return (0,)
        n = self.n
        pairs = [(a, (b - a) % n) for a in labels for b in labels if b != a]
        smallest = min(self.divisors[d] for _, d in pairs)
        return min(tuple(sorted(u * (x - a) % n for x in labels))
                   for a, d in pairs if self.divisors[d] == smallest
                   for u in self.normalizers[d])

    def extensions(self, labels):
        """Enumerate all one-label extensions of a valid parent."""
        n = self.n
        size = len(labels) + 1
        reachable = [1]
        for _ in range(size):
            previous = reachable[-1]
            row = 0
            for a in labels:
                row |= ((previous << a) & self.mask) | (previous >> (n - a))
            reachable.append(row)
        total = sum(labels)
        anchor = labels[0]
        subgroup_index = gcd(n, *(a-anchor for a in labels))
        for x in range(n):
            if x in labels:
                continue
            order = subgroup_index // gcd(subgroup_index, x-anchor)
            if order == 1 and (reachable[size] >> ((total + x) % n)) & 1:
                continue
            # In the quotient by the parent differences, a rival needs
            # j copies of x with (j-1)(x-anchor) = 0.
            if all(not ((reachable[size - j] >> ((total - (j - 1) * x) % n)) & 1)
                   for j in range(1 + order, size + 1, order)):
                yield tuple(sorted((*labels, x)))

    def orbits(self, size):
        if size < 1:
            raise ValueError("size must be positive")
        level = {(0,)}
        for _ in range(1, size):
            level = {self.canonical(child) for parent in level
                     for child in self.extensions(parent)}
            if not level:
                break
        return sorted(level)


def self_check():
    for n in range(1, 16):
        ring = Modulus(n)
        for size in range(1, min(5, n) + 1):
            expected = set()
            for tail in combinations(range(1, n), size - 1):
                labels = (0, *tail)
                if direct_valid(labels, n):
                    expected.add(ring.canonical(labels))
                if size > 1:
                    parent = labels[:-1]
                    if direct_valid(parent, n):
                        assert (labels in ring.extensions(parent)) == direct_valid(labels, n)
            assert set(ring.orbits(size)) == expected, (n, size)
    # Generating difference set with no unit difference.
    ring = Modulus(30)
    sample = (0, 6, 10, 15)
    assert gcd(30, *sample) == 1 and direct_valid(sample, 30)
    assert ring.canonical(sample) in ring.orbits(4)
    assert all(ring.canonical(tuple((u*x+t) % 30 for x in sample)) == ring.canonical(sample)
               for t in range(30) for u in range(1, 30) if gcd(u, 30) == 1)
    print("Independent multiset and affine checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--size", type=int)
    parser.add_argument("--moduli", nargs=2, metavar=("FIRST", "LAST"), type=int)
    parser.add_argument("--inspect", type=int, nargs="+", metavar="INT",
                        help="modulus followed by distinct labels")
    parser.add_argument("--pair", type=int, nargs=2, metavar=("PIVOT", "OTHER"))
    args = parser.parse_args()
    if args.check:
        self_check()
    if args.inspect:
        n, *entries = args.inspect
        if n < 1 or not entries:
            parser.error("--inspect requires a positive modulus and at least one label")
        labels = tuple(sorted(x % n for x in entries))
        if len(set(labels)) != len(labels):
            parser.error("two labels coincide in the modulus")
        rival = competitor(labels, n)
        print(f"labels={labels} target={sum(labels) % n} competitor={rival}")
        if args.pair and rival is None:
            a, b = (x % n for x in args.pair)
            profile = return_profile(labels, n, a, b)
            savings = sum(max(0, 6-l-h)*count for (l,h), count in profile.items())
            print(f"order={n // gcd(n,b-a)} returns={sorted(profile.items())} "
                  f"savings={savings} masks={sum(profile.values())}")
    if args.size and args.moduli:
        for n in range(args.moduli[0], args.moduli[1] + 1):
            reps = Modulus(n).orbits(args.size)
            print(f"size={args.size} N={n} orbits={len(reps)} {reps}", flush=True)
