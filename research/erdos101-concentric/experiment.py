"""Exact four-point line counts for two concentric regular polygons of equal order."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import gcd, isqrt, lcm


@cache
def cyclotomic(order):
    """Ascending coefficients of Phi_order, from X^order - 1 = product Phi_d."""
    poly = [-1] + [0] * (order - 1) + [1]
    for d in range(1, order):
        if order % d:
            continue
        divisor = cyclotomic(d)
        quotient = [0] * (len(poly) - len(divisor) + 1)
        for i in reversed(range(len(quotient))):
            quotient[i] = poly[i + len(divisor) - 1]
            for j, coefficient in enumerate(divisor):
                poly[i + j] -= quotient[i] * coefficient
        assert not any(poly)
        poly = quotient
    return tuple(poly)


def powers_of_root(order):
    phi = cyclotomic(order)
    power = (1,) + (0,) * (len(phi) - 2)
    powers = []
    for _ in range(order):
        powers.append(power)
        shifted = (0,) + power[:-1]
        power = tuple(c - power[-1] * f for c, f in zip(shifted, phi))
    assert power == powers[0]
    return powers


def modular_root(order, minimum=1_000_000):
    """A finite-field filter. All matches are rechecked in the cyclotomic field."""
    p = (minimum // order + 1) * order + 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += order
    for base in range(2, p):
        root = pow(base, (p - 1) // order, p)
        if all(pow(root, order // d, p) != 1 for d in range(2, order + 1)
               if order % d == 0):
            return p, root
    raise ArithmeticError("primitive root missing")


def maximize(n):
    """Return twice the maximum divided by n, the phase parity and a witness."""
    order = 2 * n
    p, root = modular_root(order)
    powers = powers_of_root(order)
    widths = range(1, (n + 1) // 2)
    residues = {i: (pow(root, i, p) + pow(root, order - i, p)) % p for i in widths}
    inverses = {i: pow(x, -1, p) for i, x in residues.items()}
    buckets = defaultdict(list)

    def equal_ratio(a, b):
        i, j = a
        u, v = b
        # (z^j+z^-j)(z^u+z^-u) = (z^v+z^-v)(z^i+z^-i)
        def indices(x, y):
            return tuple((s * x + t * y) % order for s in (-1, 1) for t in (-1, 1))
        left, right = indices(j, u), indices(v, i)
        return all(sum(powers[k][h] for k in left) == sum(powers[k][h] for k in right)
                   for h in range(len(powers[0])))

    best = (int(n % 2 == 0), 0, ())
    for i, j in combinations(widths, 2):
        phase = (j - i) % 2
        key = phase, residues[j] * inverses[i] % p
        groups = buckets[key]
        group = next((g for g in groups if equal_ratio(g[0], (i, j))), None)
        if group is None:
            group = []
            groups.append(group)
        group.append((i, j))
        degree = 2 * len(group) + int(n % 2 == 0 and phase == 0)
        if degree > best[0]:
            best = degree, phase, tuple(group)
    return best


def shared_chords(n, phase, inner_scale, outer_scale, outer_n=None):
    """Independent endpoint check, with angles in units of pi/lcm(n, outer_n).

    A chord of r*u, r*v has equation x + uv*conj(x) = r*(u+v).
    Each scale is a list of exponents representing a sum of powers of z.
    """
    outer_n = n if outer_n is None else outer_n
    order = 2 * lcm(n, outer_n)
    powers = powers_of_root(order)

    def chords(sides, offset, scale):
        result = set()
        vertices = [(offset + k * (order // sides)) % order for k in range(sides)]
        for u, v in combinations(vertices, 2):
            summands = [powers[(a + b) % order] for a in (u, v) for b in scale]
            intercept = tuple(map(sum, zip(*summands)))
            result.add(((u + v) % order, intercept))
        assert len(result) == sides * (sides - 1) // 2
        return result

    return len(chords(n, phase, inner_scale) & chords(outer_n, 0, outer_scale))


def predicted_degree(n):
    if n in (3, 4, 6, 12):
        return {3: 0, 4: 1, 6: 2, 12: 4}[n]
    if n % 2:
        return 2
    if n % 6:
        return 3
    return 7 if n % 30 == 0 else 5


def mixed_width_bound(n, m):
    """Upper certificate for the number of gap pairs at any nonunit radius ratio.

    Equality in characteristic zero survives both reductions. False collisions
    can only increase this upper bound. Equal angles give the excluded ratio 1.
    """
    order = 2 * lcm(n, m)
    keys = defaultdict(list)
    for minimum in (1_000_000, 2_000_000):
        p, root = modular_root(order, minimum)

        def widths(sides):
            return [(pow(root, k * (order // (2*sides)), p) +
                     pow(root, -k * (order // (2*sides)), p)) % p
                    for k in range(1, (sides+1)//2)]

        outer = widths(m)
        for i, x in enumerate(widths(n), 1):
            inverse = pow(x, -1, p)
            for j, y in enumerate(outer, 1):
                if i*m != j*n:
                    keys[i,j].append(y * inverse % p)
    return max(Counter(map(tuple, keys.values())).values(), default=0)


def main():
    counts = Counter()
    orders = [*range(3, 181), 210, 420]
    for n in orders:
        degree, phase, gaps = maximize(n)
        assert degree == predicted_degree(n), (n, degree, gaps)
        counts[degree] += 1
        if n <= 36 or n in (60, 90, 120):
            # Two unequal radii in the diameter-only cases (n=3,4).
            inner, outer = (0,), (0, 0)
            if gaps:
                i, j = gaps[0]
                inner, outer = (j, -j), (i, -i)
            assert 2 * shared_chords(n, phase, inner, outer) == n * degree
        if n in (12, 18, 30):
            print(f"n={n}: {degree*n//2} lines, phase={phase}, gaps={gaps}")
    # Specific golden-ratio witness and adversarial changes to its phase and scale.
    assert shared_chords(30, 0, (9, -9), (3, -3)) == 105
    assert shared_chords(30, 1, (9, -9), (3, -3)) < 105
    assert shared_chords(30, 0, (0,), (0,) * 11) == 15
    print(f"{len(orders)} exact maxima; degree frequencies: {dict(sorted(counts.items()))}")
    mixed = list(combinations(range(3, 32), 2)) + [(30, 60), (60, 90), (35, 64)]
    for n, m in mixed:
        common = gcd(n, m)
        limit = 1 if common <= 3 else 3 if common % 30 == 0 else 2
        assert mixed_width_bound(n,m) <= limit, (n,m)
    assert shared_chords(5, 2, (5, -5), (3, -3), outer_n=3) == 1
    for n, m in ((30, 60), (60, 90)):
        a = lcm(n,m) // 10
        assert 2 * shared_chords(n, 0, (3*a, -3*a), (a, -a), outer_n=m) == 7*gcd(n,m)
    print(f"{len(mixed)} mixed-order pairs satisfy the predicted width bounds")


if __name__ == "__main__":
    main()
