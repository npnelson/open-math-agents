"""Exact checks of WordCriterion.md on real symmetric inputs.

Run with python -I check_word_criterion.py. Only the standard library is used.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

LOW, HIGH, DEG = 1, 24, 6


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in a]


def trace(m):
    return sum(row[i] for i, row in enumerate(m))


def moment_array(a, b):
    # Sum the words by their first letter, with no cyclic quotient.
    d = range(len(a))
    ident = [[int(i == j) for j in d] for i in d]
    sums = {(0, 0): ident}
    m = {}
    for n, k in product(range(DEG+1), range(DEG+3)):
        if n+k == 0:
            continue
        v = mul(b, sums[n, k-1]) if k else [[0 for _ in d] for _ in d]
        if n:
            for i, row in enumerate(sums[n-1, k]):
                for j in d:
                    v[i][j] += a[i]*row[j]
        sums[n, k] = v
        if k >= 2:
            mean = F(trace(v), comb(n+k, k))
            diag = sum(a[i]**n * b[i][i]**k for i in d)
            m[n, k-2] = (mean-diag)/(k*(k-1))
    # Direct pencil powers check every coefficient through degree DEG
    # by evaluation at DEG+1 distinct slopes.
    for s in range(-3, 4):
        pencil = [[b[i][j]+int(i == j)*s*a[i] for j in d] for i in d]
        power = pencil
        for n in range(DEG+1):
            power = mul(power, pencil)
            diff = trace(power)-sum(pencil[i][i]**(n+2) for i in d)
            val = sum(comb(n, j)*s**j*m[j, n-j] for j in range(n+1))
            assert (n+1)*(n+2)*val == diff
    return m


def check_densities(a, b, m):
    levels = sorted(set(a))
    d = range(len(a))
    for n in range(DEG+1):
        q0 = q1 = F(0)
        for low, high in zip(levels, levels[1:]):
            top = [i for i in d if a[i] >= high]
            bottom = [i for i in d if a[i] <= low]
            mass = F(high**(n+1)-low**(n+1), n+1)
            first = F(high**(n+2)-low**(n+2), n+2)
            q0 += mass*sum(F(b[i][j]**2, a[i]-a[j]) for i in top for j in bottom)
            for left, right, sign in [(top, bottom, 1), (bottom, top, -1)]:
                for i in left:
                    v = {j: F(b[j][i], abs(a[i]-a[j])) for j in right}
                    form = sum(v[j]*b[j][k]*v[k] for j in right for k in right)
                    q1 += sign*(a[i]*mass-first)*form
        assert (q0, q1) == (m[n, 0], m[n, 1])


def basis():
    for n in range(DEG+1):
        for j in range(n+1):
            coeff = [0]*(n+1)
            for k, r in product(range(j+1), range(n-j+1)):
                coeff[k+r] += (comb(j, k)*(-LOW)**(j-k)
                               * comb(n-j, r)*HIGH**(n-j-r)*(-1)**r)
            yield coeff


def main():
    rng = Random(2451160)
    count = mixed = zero = 0
    spectra = [(3, 7, 11), (2, 2, 8, 13), (2, 4, 6, 9, 12), (5, 5, 5)]
    for a, _ in product(spectra, range(3)):
        d = range(len(a))
        b = [[0 for _ in d] for _ in d]
        for i in d:
            for j in range(i):
                if a[i] != a[j]:
                    b[i][j] = b[j][i] = rng.choice([-2, -1, 1, 2])
        for i in d:
            radius = sum(map(abs, b[i]))
            b[i][i] = radius+rng.randrange(3, 7)
            assert LOW < b[i][i]-radius and b[i][i]+radius < HIGH
        m = moment_array(a, b)
        check_densities(a, b, m)
        for f, g in product(basis(), repeat=2):
            value = sum(x*y*m[j, k] for j, x in enumerate(f) for k, y in enumerate(g))
            assert value >= 0
            count += 1
            mixed += min(len(f), len(g)) >= 3
            zero += value == 0
    print(f"{count} exact signs, {mixed} mixed degree tests, {zero} zeros")
    print("12 matrices, 588 pencil identities, 168 density moments")


if __name__ == "__main__":
    main()
