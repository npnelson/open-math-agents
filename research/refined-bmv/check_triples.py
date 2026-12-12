"""Integer certificate for the unrestricted three-letter comparison.

Run with Python 3.10 or later. No external dependencies. The derivation
and the degree argument for the finite polynomial check are in Triples.md.
"""
from itertools import permutations, product

E = (0, 1, 2, 4)
# Each row gives the upper triangle by rows. The Bernstein binomial
# factors are included. The common denominator is four.
DATA = (
    (8, 0, 0, 0,   0, 0, 0,   0, 0,   0),
    (18, 19, 3, 0,   27, 3, -1,   2, 0,   1),
    (29, 45, 5, -3,   213, 12, 2,   4, -1,   2),
    (30, 39, 2, -7,   606, -13, -8,   6, -3,   10),
    (19, -4, 4, -3,   869, -97, -48,   17, 8,   3),
    (10, -24, 9, -3,   595, -94, -61,   23, -10,   10),
    (3, -20, 5, 8,   343, -92, -135,   27, 36,   55),
    (0,) * 10,
    (0,) * 10,
)


def expand(row):
    it = iter(row)
    a = [[0] * 4 for _ in E]
    for i in range(4):
        for j in range(i, 4):
            a[i][j] = a[j][i] = next(it)
    return a


P = tuple(map(expand, DATA))


def det(a, n):
    ans = 0
    for perm in permutations(range(n)):
        term = 1
        for i, j in enumerate(perm):
            term *= a[i][j]
            if sum(k > j for k in perm[:i]) % 2:
                term = -term
        ans += term
    return ans


def F(a, b, c):
    return (a**6 + b**6 + c**6 + 3*a*a*b*b*c*c
            + sum(u**4*v**2 - 2*u**3*v**3
                  for u, v in permutations((a, b, c), 2)))


def check_identity(b, c):
    # Multiply by 4*b^4 to remove all denominators.
    small = c**2*(1-c)*(b-c)*((1+c)*(b+c) + 4*b)*(2*b-b*b)
    left = 4*b**4*(F(1, b, c) - F(1, b, 0)*F(1, c, 0) - small)
    right = b*b*c*c*sum(
        P[i][j][k]*b**i*(1-b)**(8-i)*c**E[k]*b**(4-E[k])
        for i, j, k in product(range(9), range(4), range(4))
    )
    if left != right:
        raise ArithmeticError((b, c, left, right))


def check_derivative():
    for i in range(9):
        d = [[(E[j]+E[k]-i)*P[i][j][k] +
              ((9-i)*P[i-1][j][k] if i else 0)
              for k in range(4)] for j in range(4)]
        if i in (0, 8):
            if any(any(row) for row in d):
                raise ArithmeticError((i, d))
            continue
        minors = [det(d, n) for n in range(1, 5)]
        print("D", i, minors)
        if min(minors) <= 0:
            raise ArithmeticError((i, minors))


if __name__ == "__main__":
    # The two sides have degree at most 14 in b and 6 in c.
    for b, c in product(range(15), range(7)):
        check_identity(b, c)
    check_derivative()
    print("Polynomial identity certified on a unisolvent grid.")
    print("All 28 leading principal minors are positive.")
