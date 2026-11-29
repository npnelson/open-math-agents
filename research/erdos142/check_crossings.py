"""Independent finite checks for the parallel-grid crossing estimates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random


DIGITS = (-1, 0, 1)
LETTERS = list(product(DIGITS, repeat=3))
WEIGHTS = Counter(x + z - 2 * y for x, y, z in LETTERS)


def four_free(points):
    return all(
        2 * y - x not in points or 3 * y - 2 * x not in points
        for x, y in combinations(sorted(points), 2)
    )


def grid(axes):
    return {sum(h * v for h, v in zip(axes, w)) for w in product(DIGITS, repeat=len(axes))}


def digits_value(w, base):
    return sum(x * base**i for i, x in enumerate(w))


def check_count():
    assert [WEIGHTS[j] for j in range(-4, 5)] == [1, 2, 4, 4, 5, 4, 4, 2, 1]
    alphabet = {0, 18, 23, 40}
    trials = 0
    for h in (1, 2, 3):
        core = grid([h])
        for size in (1, 2, 3):
            for origins in combinations(range(12), size):
                union = {a + x for a in origins for x in core}
                if four_free(union):
                    trials += 1
                    for a, c in product(origins, repeat=2):
                        hits = sum(
                            (a + x + c + z) % 2 == 0 and (a + x + c + z) // 2 in union
                            for x, z in product(core, repeat=2)
                        )
                        assert hits <= 6
    for d in range(1, 4):
        centres = {digits_value(w, 256) for w in product(alphabet, repeat=d)}
        core = grid([2 * 256**i for i in range(d)])
        union = {a + x for a in centres for x in core}
        assert four_free(union)
        assert all(2 * b - a not in centres for a, b in combinations(sorted(centres), 2))
        c = max(centres)
        hits = sum(
            (x + c + z) % 2 == 0 and (x + c + z) // 2 in union
            for x, z in product(core, repeat=2)
        )
        assert hits == 6**d
    return trials


def check_projection():
    core = grid([1, 5])
    centres = (0, 27, 52)
    assert four_free({a + x for a in centres for x in core})
    for a, b, c in product(centres, repeat=3):
        target = 2 * b - a - c
        pairs = [(u, v) for u, v in product(WEIGHTS, repeat=2) if u + 5 * v == target]
        if target == 0:
            assert pairs == [(0, 0)]
        else:
            assert all(abs(u + 5 * v) >= 2 for u, v in pairs)
        if target == 2:
            assert set(pairs) == {(2, 0), (-3, 1)}
            assert sum(WEIGHTS[u] * WEIGHTS[v] for u, v in pairs) == 28
    base = Fraction(9, 8)
    assert sum(base ** (4 * x - 1) for x in DIGITS) / 3 < Fraction(24, 25)


def check_chain():
    random = Random(142)
    for d in range(1, 11):
        target = (5 ** (d - 1) - 1) // 2
        defects = set()
        for bits in product(range(2), repeat=d - 1):
            e = (0,) + bits
            v = tuple(2 + e[i] - 5 * e[i + 1] for i in range(d - 1)) + (e[-1],)
            assert digits_value(v, 5) == target and all(-4 <= x <= 4 for x in v)
            assert sum(x != 0 for x in v) >= d - 1
            defects.add(v)
        assert len(defects) == 2 ** (d - 1)
        count = sum(prod(WEIGHTS[a] for a in v) for v in defects)
        assert 4 * count == 3 * 6**d + 2**d
        if d <= 4:
            core = grid([2 * 5**i for i in range(d)])
            L = 100 * 5**d
            centres = (0, L + target, 2 * L)
            assert four_free({b + x for b in centres for x in core})
            assert count == sum(2 * (y + target) - x in core for x, y in product(core, repeat=2))
        for _ in range(16):
            g = [random.randint(-20, 20) for _ in range(d)]
            total = sum(sum(a * b for a, b in zip(g, v)) ** 2 for v in defects)
            exact = (g[-1] - g[0]) ** 2 + sum((b - 5 * a) ** 2 for a, b in zip(g, g[1:]))
            assert 4 * total == len(defects) * exact
            assert total <= 10 * len(defects) * sum(a * a for a in g)


def check_path_types():
    zero = [(0, 0, 2), (1, 0, 1), (2, 0, 0), (0, 2, 1), (1, 2, 0), (2, 1, 2)]
    paths = [(0, 0, 0, 0, 0, 0)]
    for n in range(1, 7):
        extended = []
        for state, x, y, z, a, b in paths:
            for row, digits in enumerate(zero):
                i, j, k = digits if state == 0 else tuple(2 - v for v in digits)
                flip = row in (3, 4)
                extended.append((state ^ flip, 3*x+i, 3*y+j, 3*z+k, a + (row < 3), b + flip))
        paths = extended
        assert set(Counter(w[1] for w in paths).values()) == {2**n}
        assert set(Counter(w[3] for w in paths).values()) == {2**n}
        counts = Counter((a, b) for _, _, _, _, a, b in paths)
        degrees = Counter(y for _, _, y, _, _, _ in paths)
        assert all(degrees[y] == 3**a * 2**b for _, _, y, _, a, b in paths)
        assert all(count == comb(n, a) * comb(n-a, b) * 3**a * 2**b for (a, b), count in counts.items())
    assert 29**1200 * 4096**100 < 10**1200 * comb(1200, 500) * comb(700, 400) * 3888**100


if __name__ == "__main__":
    trials = check_count()
    check_projection()
    check_chain()
    check_path_types()
    print(f"Passed {trials} four-free families, sharp ranks 1-3, radix fibres through rank 10, "
          "path counts through rank 6, and the exact base-2.9 certificate")
