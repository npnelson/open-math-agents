"""Reproduce the tight cases and exhaust the five-label obstructions in BetterPairs.md."""

from itertools import combinations, permutations
from math import gcd, lcm

from search import Modulus, direct_valid, return_profile


def direct_loss(labels, modulus, a, b):
    """Count just the three short types by testing signed subset sums."""
    step = (b - a) % modulus
    outside = [x for x in labels if x not in (a, b)]
    sizes = {}
    for size in range(len(outside) + 1):
        for mask in combinations(outside, size):
            residue = (sum(mask) - size * a) % modulus
            assert residue not in sizes
            sizes[residue] = size
    loss = 0
    for residue, size in sizes.items():
        at_two = sizes.get((residue + 2 * step) % modulus)
        at_three = sizes.get((residue + 3 * step) % modulus)
        if at_two == size:
            loss += 2
        elif at_two == size - 1 or at_three == size + 1:
            loss += 1
    return loss


def pairs(labels, modulus):
    return [(a, b) for a, b in permutations(labels, 2) if 4 * (b - a) % modulus]


def pilot():
    orbits = checks = tight = 0
    for size, low, high in [(3, 4, 16), (4, 8, 32), (5, 16, 45), (6, 60, 64)]:
        masks = 2 ** (size - 2)
        for modulus in range(low, high + 1):
            for labels in Modulus(modulus).orbits(size):
                assert direct_valid(labels, modulus)
                scores = {}
                for a, b in pairs(labels, modulus):
                    value = direct_loss(labels, modulus, a, b)
                    profile = return_profile(labels, modulus, a, b)
                    assert value == sum(max(0, 6 - l - h) * count
                                        for (l, h), count in profile.items())
                    scores[a, b] = value
                    checks += 1
                best = min(scores.values())
                assert 2 * best <= masks
                if 2 * best == masks:
                    tight += 1
                    assert any((3 * b - 2 * a) % modulus in set(labels) - {a, b}
                               and 2 * loss == masks for (a, b), loss in scores.items())
                orbits += 1
    assert (orbits, checks, tight) == (706, 10718, 21)
    print(f"Pilot: {orbits} orbits, {checks} ordered pairs, {tight} tight orbits with a triple.")


def five_labels():
    candidates = valid = worst = 0
    for order_g in range(1, 37):
        if 4 % order_g == 0:
            continue
        for order_x in range(1, 37):
            modulus = lcm(order_g, order_x)
            g = modulus // order_g
            for unit in range(order_x):
                if gcd(unit, order_x) != 1:
                    continue
                x = unit * (modulus // order_x)
                labels = tuple(sorted({0, g, 5 * g % modulus, x, (x + 2 * g) % modulus}))
                if len(labels) != 5:
                    continue
                candidates += 1
                if not direct_valid(labels, modulus):
                    continue
                valid += 1
                best = min(direct_loss(labels, modulus, a, b) for a, b in pairs(labels, modulus))
                assert best <= 4, (modulus, labels, best)
                worst = max(worst, best)
    assert (candidates, valid, worst) == (12485, 9384, 4)
    print(f"Five labels: {candidates} parameter choices, {valid} valid, worst minimum {worst}/8.")


def adversarial_examples():
    labels = (0, 4, 20, 39, 47)
    assert direct_valid(labels, 48)
    assert all((3*b - 2*a) % 48 not in set(labels) - {a, b} for a, b in pairs(labels, 48))
    assert direct_loss(labels, 48, 0, 4) == 5
    assert direct_loss(labels, 48, 0, 39) == 0
    for n in range(5, 13):
        modulus = 2**n - 1
        labels = tuple(2**j for j in range(n))
        for a, b in pairs(labels, modulus):
            loss = direct_loss(labels, modulus, a, b)
            adjacent = (2*a) % modulus == b or (2*b) % modulus == a
            if adjacent:
                assert loss == 2**(n-3)
            else:
                assert loss >= 5 * 2**(n-5)
    print("Pattern-free example and binary cycles of sizes 5 through 12 passed.")


if __name__ == "__main__":
    pilot()
    five_labels()
    adversarial_examples()
