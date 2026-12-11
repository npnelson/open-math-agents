"""Exact obstruction to monotone deformation, as described in RealPencil.md."""

from itertools import product
from math import comb

A = ((1000, 0, 0), (0, 18, 0), (0, 0, 127))
B = ((177, 15, 52), (15, 934, -241), (52, -241, 117))
N, M = 7, 15
EXPECTED = -23133680502569601298707032955415313383423587880356822335497697822


def multiply(left, right):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*right)]
            for row in left]


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def words(n, m):
    zero = [[0] * 3 for _ in range(3)]
    identity = [[int(i == j) for j in range(3)] for i in range(3)]
    table = {(0, 0): identity}
    for i, j in product(range(n + 1), range(m + 1)):
        if i + j:
            left = multiply(A, table.get((i - 1, j), zero))
            right = multiply(B, table.get((i, j - 1), zero))
            table[i, j] = [[a + b for a, b in zip(row, other)]
                           for row, other in zip(left, right)]
    return table


def check():
    (a, b, c), (_, d, e), (_, _, f) = B
    assert B == tuple(zip(*B))
    minors = (a, a*d - b*b, a*d*f + 2*b*c*e - a*e*e - d*c*c - f*b*b)
    assert min(minors) > 0
    assert all(A[i][i] > 0 for i in range(3))
    w = words(N, M)
    xx = trace(multiply(multiply(A, A), w[N - 1, M]))
    xy = trace(multiply(multiply(A, B), w[N, M - 1]))
    total = trace(multiply(A, w[N, M]))
    assert xx + xy == total
    defect = (N + M) * xx - N * total
    assert defect == EXPECTED < 0
    assert xy * comb(N + M - 1, M) > xx * comb(N + M - 1, N)
    print("Leading minors of B", minors)
    print("Deformation defect", defect)


if __name__ == "__main__":
    check()
