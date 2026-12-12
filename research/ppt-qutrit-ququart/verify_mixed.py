"""Exact test of the qutrit-ququart state in mixed_data.py.

Requires SymPy and python-flint. No floating-point decisions or external solvers.
"""

from itertools import combinations
import sympy as s
from flint import fmpz_mat
from mixed_data import REAL, IMAG, RAYS, WITNESSES


def exact_int(x):
    x = s.expand(x)
    assert x.is_Integer
    return int(x)


def flint(M):
    return fmpz_mat([[exact_int(x) for x in row] for row in M.tolist()])


def positive(M):
    H = M.expand()
    assert H == H.H
    A, B = H.as_real_imag()
    G = A.row_join(-B).col_join(B.row_join(A))
    for j in range(1, G.rows + 1):
        assert flint(G[:j, :j]).det() > 0


def partial(M, n):
    # Transpose the first subsystem when the second dimension is n.
    return s.Matrix(
        M.rows, M.cols, lambda i, j: M[n * (j // n) + i % n, n * (i // n) + j % n]
    )


def unpack(data, n):
    assert len(data) == n * n
    x = s.diag(*data[:n])
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        z = data[n + k] + s.I * data[n * (n + 1) // 2 + k]
        x[i, j] = z
        x[j, i] = s.conjugate(z)
    return x


def entanglement(R):
    U = s.kronecker_product(
        s.Matrix([[1, 0, 0], [0, 1, 0], [0, 1, 0], [0, 0, 1]]), s.eye(4)
    )
    for i in range(3):
        W, Y, Z = [unpack(WITNESSES[3 * i + j], n) for j, n in enumerate((8, 12, 16))]
        G = U.H * (s.kronecker_product(s.eye(2), W) - partial(Z, 8)) * U - partial(Y, 4)
        for L in (Y, Z, G):
            positive(L)
        cols = [k for k in range(12) if k // 4 != i]
        gap = exact_int((W * R.extract(cols, cols)).trace())
        print("Omitted row", i, "witness value", gap)
        assert gap < 0


def ray(N, data):
    alpha = s.Matrix([data[j] + s.I * data[j + 3] for j in range(3)])
    free = data[6:8]
    rhs = s.Matrix([data[8 + j] + s.I * data[10 + j] for j in range(2)])
    L = s.kronecker_product(alpha.T, s.eye(4)) * N
    pivot = [j for j in range(6) if j not in free]
    A = L[:, pivot]
    d = A.det(method="domain-ge").expand()
    assert d != 0
    z = (-A.adjugate() * L[:, free] * rhs).expand()
    h = s.zeros(6, 1)
    for j, i in enumerate(pivot):
        h[i] = z[j]
    for j, i in enumerate(free):
        h[i] = (d * rhs[j]).expand()
    M = (N * h).expand().reshape(3, 4)
    assert (alpha.T * M).expand() == s.zeros(1, 4) and alpha != s.zeros(3, 1)
    assert M.rank() == 2
    return h


def pack(H):
    A, B = H.expand().as_real_imag()
    return list(A.diagonal()) + [
        T[i, j] for T in (A, B) for i, j in combinations(range(6), 2)
    ]


def decomposition(N):
    vecs = [ray(N, d) for d in RAYS]
    E = flint(s.Matrix([pack(x * x.H) for x in vecs]).T)
    target = flint(s.Matrix(pack(s.eye(6))))
    weights = E.solve(target)
    assert E * weights == target and all(x > 0 for x in weights.entries())
    print(len(vecs), "positive rank-two terms, all 36 real coordinates match.")


if __name__ == "__main__":
    N = s.Matrix(REAL) + s.I * s.Matrix(IMAG)
    R = (N * N.H).expand()
    assert N.rank() == 6
    positive(partial(R, 4))
    print("Rank six, positive definite partial transpose. Trace", R.trace())
    entanglement(R)
    decomposition(N)
