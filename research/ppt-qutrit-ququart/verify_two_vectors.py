"""Exact one-vector obstruction and two-vector certificate at ranks (6,10).

Run with assertions enabled. Only SymPy and Python's standard library are needed.
"""

import sympy as s

Q = s.Rational
I = s.eye(6)
N = s.Matrix(12, 6, lambda m, n: int(m // 4 + m % 4 == n))
K = s.diag(Q(85, 7), 3, 1, 1, 3, Q(85, 7))
K[0, 3] = K[3, 0] = K[2, 5] = K[5, 2] = Q(1, 2)
D0 = s.Matrix([[7, 0, 0, -8], [0, -30, 0, 0], [0, 0, 9, 0]])
D1 = D0[::-1, ::-1]
J = D0.reshape(12, 1).row_join(D1.reshape(12, 1))


def pt(M):
    return s.Matrix(12, 12, lambda i, j: M[4 * (j // 4) + i % 4, 4 * (i // 4) + j % 4])


def hankel(H):
    return N * H * N.T


def strict(M):
    assert M == M.T
    return all(M[:i, :i].det() > 0 for i in range(1, M.rows + 1))


def state():
    R = hankel(K)
    S = pt(R)
    assert strict(K) and N.rank() == R.rank() == 6
    assert R.trace() == Q(296, 7) and pt(S) == R
    assert J.rank() == 2 and S * J == s.zeros(12, 2)
    keep = [i for i in range(12) if i not in (0, 1)]
    assert strict(S[keep, keep])
    assert S.rank() == 10
    assert (
        s.Matrix.vstack(
            *[
                R[4 * i : 4 * i + 4, 4 * j : 4 * j + 4].reshape(1, 16)
                for i in range(3)
                for j in range(3)
            ]
        ).rank()
        == 9
    )
    basis = [pt(hankel(I[:, i] * I[j, :])) for i in range(6) for j in range(6)]
    constraints = s.Matrix.hstack(
        *[(Y * J).reshape(24, 1).col_join((J.T * Y).reshape(24, 1)) for Y in basis]
    )
    compression = s.Matrix.hstack(*[(J.T * Y * J).reshape(4, 1) for Y in basis])
    assert constraints.rank() == 35 and compression.rank() == 4
    print(
        "PPT (6,10), trace 296/7, nine independent blocks, extremality rank 35, compression rank 4."
    )


def orbit(h):
    # Sum over reversal, then average over the three phases.
    v = s.Matrix(h)
    assert (N * v).reshape(3, 4).rank() <= 2
    w = v[::-1, :]
    M = v * v.T + w * w.T
    return s.Matrix(6, 6, lambda i, j: M[i, j] if (i - j) % 3 == 0 else 0)


def decomposition():
    K0 = s.diag(10, 2, 1, 1, 2, 10)
    assert K == Q(3, 4) * K0 + Q(95, 28) * orbit(I[:, 0]) + orbit(I[:, 1]) + Q(
        1, 8
    ) * orbit([1, 0, 1, 1, 2, 3])
    print(
        "Schmidt-number upper certificate verified modulo the moment integral for K0."
    )


def products():
    r = s.Symbol("r")
    f = 7 - 30 * r + 9 * r**2
    g = 9 - 30 * r + 7 * r**2
    assert s.gcd(f - r * g, f**2 - 64 * r**3) == 1
    assert D1[2, 3] == 7
    print("No product gives zero compression.")


def eliminate():
    u, v, U, V, t, T, z = s.symbols("u v U V t T z")
    m = s.Matrix([1, z, z**2, z**3])

    def equations(x, y, D):
        A, B, C = D * m
        P = y[0] + y[1] * z + z**2
        return [
            s.rem(f, P, z).expand().coeff(z, j)
            for f in (A - x[0] * C, B - x[1] * C)
            for j in (0, 1)
        ]

    x = (u, v)
    y = (U, V)
    for d in [1, 0]:
        polys = equations(x, y, d * D0 + t * D1) + equations(y, x, d * D0 + T * D1)
        if d == 0:
            polys.extend([t - 1, T - 1])
        basis = s.groebner(polys, t, T, u, U, v, V, domain=s.QQ, order="grevlex")
        assert list(basis) == [1]
    # With x=(0,1,0), the constant column alone rules out the pencil.
    assert (D0[:, 0].row_join(D1[:, 0]))[[0, 2], :].det() != 0
    print("Two unit ideals over Q and the exceptional row direction verified.")


def mixture():
    h = s.Matrix([1, 2, 1, -1, -2, -1])
    omega = (-1 + s.sqrt(3) * s.I) / 2

    def test(z):
        w = s.Matrix([(z**j * h[j]).expand() for j in range(6)])
        v = N * w
        assert v.reshape(3, 4).rank() == 2
        return (J.T * pt(v * v.H) * J).expand()

    B = test(1)
    assert B == s.Matrix([[-2421, -3546], [-3546, -2421]])
    C = B + test(omega)
    assert C == C.H and C.trace() == -9684
    assert C.det().expand() == 4842**2 - 3546**2 > 0
    print(
        "Two-vector sum is negative definite. Eigenvalues -8388 and -1296 before normalization."
    )


if __name__ == "__main__":
    state()
    decomposition()
    products()
    eliminate()
    mixture()
