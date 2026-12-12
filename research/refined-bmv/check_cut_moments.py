"""Exact checks of the cut recurrence, polynomial reconstruction and endpoint terms.

Run python -I check_cut_moments.py. No packages or external data required.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

K = 8
J = 8
L, R = 1, 24


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, c)) for c in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def direct(a, b):
    """Word sums by first letter. Separately compute the pinched block powers."""
    d = range(len(a))
    pinch = [[b[i][j] if a[i] == a[j] else 0 for j in d] for i in d]
    blocks = [eye(len(a))]
    for _ in range(K+2):
        blocks.append(mul(pinch, blocks[-1]))
    sums = {(0, 0): blocks[0]}
    target, vertical = {}, {}
    for j, m in product(range(J+1), range(K+3)):
        if not j+m:
            continue
        mat = mul(b, sums[j, m-1]) if m else [[0 for _ in d] for _ in d]
        if j:
            for i in d:
                for h in d:
                    mat[i][h] += a[i]*sums[j-1, m][i][h]
        sums[j, m] = mat
        if m >= 2:
            raw = F(trace(mat), comb(j+m, m))
            diag = sum(a[i]**j*b[i][i]**m for i in d)
            block = sum(a[i]**j*blocks[m][i][i] for i in d)
            target[j, m-2] = (raw-diag)/(m*(m-1))
            vertical[j, m-2] = F(block-diag, m*(m-1))
    return target, vertical


def cut(a, b, t):
    """Evaluate all coefficients of the graph recurrence at one interior point."""
    top = [i for i, v in enumerate(a) if v > t]
    bot = [i for i, v in enumerate(a) if v < t]
    assert len(top)+len(bot) == len(a) and top and bot
    u, v = range(len(top)), range(len(bot))
    plus = [[b[i][j] for j in top] for i in top]
    minus = [[b[i][j] for j in bot] for i in bot]
    bridge = [[b[i][j] for j in bot] for i in top]
    p = [a[i]-t for i in top]
    q = [t-a[i] for i in bot]
    x = [[[F(bridge[i][j], p[i]+q[j]) for i in u] for j in v]]
    bx = [mul(bridge, x[0])]
    for k in range(1, K+1):
        right = mul(x[-1], plus)
        left = mul(minus, x[-1])
        nonlinear = [mul(x[r], bx[k-2-r]) for r in range(k-1)]
        x.append([[(p[i]*left[j][i] + q[j]*right[j][i] +
                    q[j]*p[i]*sum(m[j][i] for m in nonlinear))/(p[i]+q[j])
                   for i in u] for j in v])
        bx.append(mul(bridge, x[-1]))
    return list(map(trace, bx))


def lagrange(nodes, i):
    coeff = [F(1)]
    for j, x in enumerate(nodes):
        if j != i:
            coeff = [(c-x*d)/(nodes[i]-x) for c, d in zip([0]+coeff, coeff+[0])]
    return coeff


def realify(re, im):
    # The real matrix has twice the original trace on every word.
    assert re == list(map(list, zip(*re)))
    assert all(im[i][j] == -im[j][i] for i in range(len(re)) for j in range(len(re)))
    return [x+[-z for z in y] for x, y in zip(re, im)]+[y+x for x, y in zip(re, im)]


def cases():
    yield (3, 7, 11), [[8, 2, -1], [2, 11, 3], [-1, 3, 13]]
    b = [[8, 2, -1, 1], [2, 10, 2, -1], [-1, 2, 12, 1], [1, -1, 1, 8]]
    yield (2, 2, 8, 13), b
    yield (4, 4, 4, 4), b
    yield (2, 5, 8, 13), b
    re = [[10, 2, -1], [2, 9, 1], [-1, 1, 12]]
    im = [[0, 1, -2], [-1, 0, 2], [2, -2, 0]]
    for a in [(2, 6, 9), (2, 2, 9)]:
        yield a+a, realify(re, im)
    yield (3, 3, 7, 7), [[8, 0, 1, 1], [0, 8, 1, 1], [1, 1, 8, 0], [1, 1, 0, 8]]


def main():
    examples = intervals = checks = atoms = signs = 0
    for a, b in cases():
        examples += 1
        for i, row in enumerate(b):
            radius = sum(map(abs, row))-abs(row[i])
            assert L < row[i]-radius and row[i]+radius < R
        target, vertical = direct(a, b)
        atoms += any(vertical.values())
        recovered = vertical.copy()
        levels = sorted(set(a))
        for low, high in zip(levels, levels[1:]):
            intervals += 1
            nodes = [low+F((i+1)*(high-low), K+2) for i in range(K+1)]
            coeff = [[F(0)]*(K+1) for _ in range(K+1)]
            for i, t in enumerate(nodes):
                y = cut(a, b, t)
                # Balanced-degree Bernstein tests in the second coordinate.
                for r in range(K+1):
                    value = sum(comb(r, s)*(-L)**(r-s)*comb(K-r, h)*R**(K-r-h)*
                                (-1)**h*y[s+h] for s in range(r+1) for h in range(K-r+1))
                    assert value >= 0
                    signs += 1
                pol = lagrange(nodes, i)
                for k, h in product(range(K+1), repeat=2):
                    coeff[k][h] += y[k]*pol[h]
            # An extra point, deliberately off the interpolation grid.
            t = low+F(high-low, K+3)
            extra = cut(a, b, t)
            for k, row in enumerate(coeff):
                assert not any(row[k+1:])
                assert sum(c*t**h for h, c in enumerate(row)) == extra[k]
                for j in range(J+1):
                    recovered[j, k] += sum(c*F(high**(h+j+1)-low**(h+j+1), h+j+1)
                                           for h, c in enumerate(row))
        assert recovered == target
        checks += len(target)
    assert atoms and intervals
    print(f"{examples} inputs, {intervals} open intervals, {atoms} nonzero vertical corrections")
    print(f"{checks} exact word moments reconstructed, {signs} sampled cut signs")


if __name__ == "__main__":
    main()
