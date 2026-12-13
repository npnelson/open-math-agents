"""Exact checks for AllQuotients.md and ScalarCost.md. Run with assertions enabled."""

import sympy as sp


def pt(X, m, n):
    assert X.shape == (m * n, m * n)
    return sp.Matrix(
        m * n, m * n, lambda i, j: X[(j // n) * n + i % n, (i // n) * n + j % n]
    )


def projection_example():
    # f_t = a_3(t) tensor a_4(t), t=0,...,5.
    F = sp.Matrix(12, 6, lambda i, j: sp.Integer(j) ** (i // 4 + i % 4))
    R = F * F.T
    assert R.rank() == 6 and pt(R, 3, 4) == R
    a = (F[:, 0] + F[:, 1]).reshape(3, 4)
    x = sp.Matrix([[0, -1, 1]])
    assert a.rank() == 2 and x * a == sp.zeros(1, 4)
    p, q = sp.symbols("p q", real=True)
    for y in (sp.Matrix([[1, 0, 0]]), sp.Matrix([[1, sp.I, 2]])):
        b = y * a
        C = sp.Matrix.hstack(*b.nullspace()).T
        P = sp.kronecker_product(y.col_join(x), C)
        Pc = sp.kronecker_product(y.conjugate().col_join(x), C)
        assert C.rank() == 3 and (C * b.T).applyfunc(sp.simplify) == sp.zeros(3, 1)
        S = P * R * P.H
        assert (pt(S, 2, 3) - Pc * R * Pc.H).applyfunc(sp.simplify) == sp.zeros(6)
        assert (Pc * F[:, :2]).applyfunc(sp.simplify).rank() <= 1
        assert pt(S, 2, 3).applyfunc(sp.simplify).rank() == 5
    # In the chart b_0 != 0 use a polynomial projection killing b.
    y = sp.Matrix([[p, q, 0]])
    b = y * a
    C = sp.Matrix.hstack(-b[:, 1:].T, b[0] * sp.eye(3))
    P = sp.kronecker_product(y.col_join(x), C)
    assert (P * a.reshape(12, 1)).applyfunc(sp.expand) == sp.zeros(6, 1)
    assert (P * F[:, :2]).rank() == 1
    print("Birank (6,6), rank-two direction, projected PT rank five verified.")


def algebra():
    h = sp.Symbol("h")
    assert sp.series((1 + h) ** -4, h, 0, 3).removeO() == 1 - 4 * h + 10 * h**2
    assert sp.discriminant(h**2 + 4 * h + 10, h) == -24
    assert (-4) ** 2 - 2 * 10 == -4
    # Check the real linear expression after the displacement square cancels.
    B = sp.Matrix([[1 + sp.I, -3, 4, 0], [3, 0, -sp.I, 2]])
    T = sp.Matrix([[2, 3 * sp.I, -1, 2], [1, 1 + sp.I, 3, -sp.I]])
    W = B * B.H + sp.diag(1, 3)
    X = sp.eye(4).row_join(B.H).col_join(B.row_join(W))
    L = (-T).row_join(sp.eye(2))
    for A in (sp.Matrix([[1, sp.I], [-sp.I, 1]]), sp.Matrix([[2, sp.I], [-sp.I, 3]])):
        diff = sp.trace(A * L * X * L.H) - sp.trace(T.H * A * T)
        lin = sp.trace(A * W) - 2 * sp.re(sp.trace((A * T).H * B))
        assert sp.simplify(diff - lin) == 0
    A = (sp.eye(2) + T * T.H).inv()
    Q = (L.H * A * L).applyfunc(sp.simplify)
    assert (Q * Q - Q).applyfunc(sp.simplify) == sp.zeros(6)
    assert Q.H == Q and Q.trace() == 2
    assert Q[4:, 4:] == A.applyfunc(sp.simplify)
    assert (Q[4:, :4] + A * T).applyfunc(sp.simplify) == sp.zeros(2, 4)
    print("Chern arithmetic, cost cancellation and rank-two projector example verified.")


def sharp_example():
    M = sp.Symbol("M", real=True)
    N = sp.zeros(12, 6)
    for i in range(12):
        N[i, i // 4 + i % 4] = 1
    assert N.rank() == 6
    D = sp.diag(36, 4, 1, 1, 2, M)
    Y = pt(N * D * N.T, 3, 4)
    assert [sp.expand(Y[:i, :i].det()) for i in range(1, 13)] == [
        36,
        144,
        144,
        144,
        576,
        320,
        240,
        240,
        240,
        180,
        99,
        33 * (3 * M - 13),
    ]
    h = sp.Matrix([-5, -2, 1, 1, 0, -sp.Rational(1, 3)])
    assert (N * h).reshape(3, 4).rank() == 2
    z = sp.Symbol("z")
    root = sp.Poly(z**2 - z + 1, z)
    G = sp.diag(11, 0, 0, 0, 0, 0)
    for l in range(6):
        w = sp.Matrix([z ** (j * l % 6) * h[j] for j in range(6)])
        wc = sp.Matrix([z ** ((-j * l) % 6) * h[j] for j in range(6)])
        G += w * wc.T / 6
    G = G.applyfunc(lambda f: sp.rem(f, root.as_expr(), z))
    assert D.inv() * G == sp.diag(1, 1, 1, 1, 0, 1 / (9 * M))
    a, b, c, d, e, f = sp.symbols("a b c d e f")
    V = (N * sp.Matrix([a, b, c, d, e, f])).reshape(3, 4)
    assert V[:, 1:].det().expand() == sp.expand(
        2 * c * d * e - b * e**2 + (b * d - c**2) * f - d**3
    )
    t = sp.Rational(1, 13500)
    limits = [sp.Rational(1, 10), sp.Rational(1, 100), sp.Rational(7, 8)]
    terms = [8 * t, 16 * t**2, 9 * 1000 * t]
    assert all(v < u**3 for v, u in zip(terms, limits, strict=True)) and sum(limits) < 1
    assert 1 / sp.Integer(18000) < t
    print(
        "Sharp family, exact leading minors, Fourier average, determinant identity and strict gap verified."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    projection_example()
    algebra()
    sharp_example()
