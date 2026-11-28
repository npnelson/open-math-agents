"""Exact path-elimination and false-incidence checks on the affine cubic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd


def join(p, q):
    x, y = p
    u, v = q
    a, b, c = y - v, u - x, x*v - u*y
    scale = gcd(gcd(a, b), c)
    if (a, b, c) < (0, 0, 0):
        scale = -scale
    return a // scale, b // scale, c // scale


def check(xs, pins):
    A = [(x, x**3) for x in xs]
    all_lines = Counter(join(p, q) for p, q in combinations(A + pins, 2))
    assert max(all_lines.values()) <= 6  # Five points would contribute ten pairs.
    true_paths = raw_only = diagonal_raw = distinct_checks = 0
    chords = {(x, p): join((x, x**3), p) for x in xs for p in pins}
    for p, q in permutations(pins, 2):
        for x in xs:
            a, b, c = chords[x, p]
            for z in xs:
                d, e, f = chords[z, q]
                X, Y, Z = b*f-c*e, c*d-a*f, a*e-b*d
                if not Z:  # Parallel lines or identical lines.
                    continue
                raw = Y*Z**2 == X**3
                if x == z:
                    assert raw
                    diagonal_raw += 1
                    continue
                u, v = p
                s, t = q
                if x == u or z == s:  # Vertical legs have no other affine cubic point.
                    continue
                U = Fraction(u*x*x-v, x-u)
                V = Fraction(s*z*z-t, z-s)
                y = (V-U)/(z-x)
                residual = (V-U)**2 + x*(z-x)*(V-U) == U*(z-x)**2
                assert residual == (y*y+x*y == U and y*y+z*y == V)
                actual = raw and X != x*Z and X != z*Z
                assert actual == (residual and y not in (x, z))
                if actual:
                    assert y == Fraction(X, Z)
                true_paths += actual
                raw_only += raw and not actual
                distinct_checks += 1
    assert true_paths and raw_only and diagonal_raw
    print(f"marks={len(A)} pins={len(pins)} distinct_chart_checks={distinct_checks} "
          f"proper_affine_meets={true_paths} spurious_off_diagonal={raw_only} "
          f"spurious_diagonal_tests={diagonal_raw}")


if __name__ == "__main__":
    # Generate external centers on secants. Accept each only if the cap survives.
    xs = list(range(-5, 6))
    marks = [(x, x**3) for x in xs]
    pins = []
    for a, b in combinations(xs, 2):
        u = 7 + len(pins) % 5
        p = (u, (a*a+a*b+b*b)*u-a*b*(a+b))
        if p in pins or p[1] == u**3:
            continue
        pencil = Counter(join(p, q) for q in marks + pins)
        if max(pencil.values()) <= 3:
            pins.append(p)
        if len(pins) == 12:
            break
    check(xs, pins)
