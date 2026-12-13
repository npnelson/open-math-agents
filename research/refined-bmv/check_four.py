"""Exact polynomial checks for the three-level (4,4) proof in Four.md.

No packages are required. Integer grid sizes exceed the separate degrees.
All identically-zero assertions are polynomial identities, including at ties.
"""
from itertools import combinations, combinations_with_replacement, product
from math import prod


def verify(left, right):
    if left != right:
        raise ArithmeticError((left, right))


def residual(a, b, c, d):
    y = (a, b, c, d)
    return (sum(prod(u) for u in combinations_with_replacement(y, 4))
            - 5 * sum((u*v)**2 for u, v in combinations(y, 2)) - 5 * prod(y))


def matrices(x):
    """The middle level x is an indeterminate. Indices 0,1,2 mean 0,x,1."""
    h = (1-x)**2 * (1+3*x+x*x)
    y = (1-x)**2
    return {
        (0, 0): [[0, 0, 0], [0, 0, 0], [0, 0, 0]],
        (0, 1): [[x**4, 0, 0], [0, 0, 0], [0, 0, x*y*(4+x)]],
        (0, 2): [[1, h, 0], [h, y*(1+4*x), 0], [0, 0, 0]],
        (1, 1): [[0, 0, 0], [0, 0, 0], [0, 0, 4*x*y]],
        (2, 2): [[0, 0, 0], [0, 4*x*y, 0], [0, 0, 0]],
        (1, 2): [[h, y*(1+4*x), y*x*(4+x)],
                 [y*(1+4*x), y*(1+5*x), 4*x*y],
                 [y*x*(4+x), 4*x*y, y*x*(5+x)]],
    }


def check_levels():
    for x in range(13):
        m = matrices(x)
        u = (0, x, 1)
        for i, j, k, l in product(range(3), repeat=4):
            first = m[min(i, k), max(i, k)][j][l]
            second = m[min(j, l), max(j, l)][i][k]
            verify(residual(u[i], u[j], u[k], u[l]), first+second)
        h = m[0, 2][0][1]
        verify(m[0, 2][1][1]-h*h, x**3*(1-x)**2*(10-4*x*x-x**3))
        v = m[1, 2]
        verify(v[0][0]*v[1][1]-v[0][1]**2, 5*x**3*(1-x)**4)
        for row in v:
            verify((1+x)*row[0], row[1]+x*row[2])


def cubic(a, c):
    return (7*(a**3+c**3)-3*a*c*(a+c), -3*(a*a+c*c)-2*a*c, 4*(a+c))


def quadratic(a, c):
    return (6*(a*a+c*c)-8*a*c, -2*(a+c), 4)


def kernel(coeff, b, d):
    u, v, w = coeff
    return u+v*(b+d)+w*b*d


def det(coeff):
    u, v, w = coeff
    return u*w-v*v


def check_shift():
    for a, c in product(range(5), repeat=2):
        verify(det(cubic(a, c)), (a-c)**2*(19*a*a+42*a*c+19*c*c))
        verify(det(quadratic(a, c)), 20*(a-c)**2)
    for a, b, c, d, t in product(range(5), repeat=5):
        r = residual(a, b, c, d)
        for p, f in [(t, cubic), (t*t, quadratic)]:
            r += p * (kernel(f(a, c), b, d) + kernel(f(b, d), a, c))
        verify(residual(a+t, b+t, c+t, d+t), r)


if __name__ == "__main__":
    check_levels()
    check_shift()
    print("Verified all 81 label patterns, both nontrivial blocks and the shift identities.")
