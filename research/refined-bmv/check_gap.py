"""Exact rational tests of the integrated clipping bound and product gap.

Choose A=diag(x**(2*m*(m-1))) and C=U diag(y**2) Uᵀ. These powers
make the direct word mean and every intermediate matrix rational.
Only the Python standard library is needed.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def sandwich(s, a):
    return [[s[i]*v*s[j] for j, v in enumerate(row)] for i, row in enumerate(a)]


def word_mean(n, m, a, b, identity):
    # Clear denominators before the first-letter recurrence.
    da = lcm(*(t.denominator for t in a))
    db = lcm(*(t.denominator for row in b for t in row))
    ai = [int(t*da) for t in a]
    bi = [[int(t*db) for t in row] for row in b]
    sums = {(0, 0): identity}
    for i, j in product(range(n+1), range(m+1)):
        if i == j == 0:
            continue
        if i == 0:
            sums[i, j] = multiply(bi, sums[i, j-1])
            continue
        w = [[x*e for e in row] for x, row in zip(ai, sums[i-1, j])]
        if j:
            other = multiply(bi, sums[i, j-1])
            w = [[x+y for x, y in zip(r, s)] for r, s in zip(w, other)]
        sums[i, j] = w
    return F(trace(sums[n, m]), comb(n+m, n)*da**n*db**m)


def check(n, m, x, v, y):
    ix = range(len(x))
    identity = [[int(i == j) for j in ix] for i in ix]
    # Householder matrix with its own inverse.
    norm = sum(t*t for t in v)
    u = [[int(i == j)-F(2*v[i]*v[j], norm) for j in ix] for i in ix]
    assert multiply(u, u) == identity

    def c_half_power(k):
        return multiply([[z*t**k for z, t in zip(row, y)] for row in u], u)

    a = [F(t)**(2*m*(m-1)) for t in x]
    s = [F(t)**(-m*n) for t in x]
    b = sandwich(s, c_half_power(2))
    mean = word_mean(n, m, a, b, identity)

    def pair(k, l):
        low, high = sorted((y[k]**2, y[l]**2))
        return F(m*low*high**(m-1)-(m-2)*high**m, 2)

    weights = [[pair(k, l) for l in ix] for k in ix]
    half = c_half_power(m)
    power = [F(t)**(2*m*(n+m-1)) for t in x]
    moment = energy = integrated = 0
    for i, j in product(ix, repeat=2):
        if a[i] == a[j]:
            coeff = s[i]**2
        else:
            segment = F(m-1, n+m-1)*(power[i]-power[j])/(a[i]-a[j])
            coeff = (s[i]*s[j])**2 * segment
        z = [u[i][k]*u[j][k] for k in ix]
        integrated += coeff*sum(z[k]*z[l]*weights[k][l] for k, l in product(ix, repeat=2))
        moment += s[i]**2 * half[i][j]**2
        energy += (s[i]-s[j])**2 * half[i][j]**2

    loss = F(m-1, 3*m)*energy if n == m else 0
    middle = moment - energy/2
    assert mean >= integrated >= moment-loss >= middle, (n, m, x)
    root = sandwich([F(t)**(-n) for t in x], c_half_power(2))
    full = identity
    for _ in range(m):
        full = multiply(full, root)
    gap = F(m+2, 6*m) if n == m else F(1, 2)
    assert middle >= trace(full)
    assert mean >= trace(full) + gap*energy
    if n == m == 2:
        assert mean == trace(full) + energy/3
    return int(energy > 0)


if __name__ == "__main__":
    cases = [
        ([1, 1, 2], [1, 2, 3], [1, 3, 3]),
        ([1, 2, 4, 8], [1, -1, 3, -4], [1, 2, 3, 5]),
        ([1, F(1001, 1000), F(999, 1000)], [10**6, 1, -2], [999999, 10**6, 1000001]),
        ([F(1, 2), 1, 3, 4, 7], [2, 0, -1, 3, 1], [7, 5, 5, 3, 1]),
        ([1, 1], [1, 2], [2, 2]),
    ]
    total = noncommuting = equal = 0
    for x, v, y in cases:
        for m in [*range(2, 12), 13, 16]:
            for n in range(1, m+1):
                noncommuting += check(n, m, x, v, y)
                equal += int(n == m)
                total += 1
    print(total, "exact comparisons,", noncommuting, "noncommuting,", equal, "equal-count")
