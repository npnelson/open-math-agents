"""Exact checks for the ten slopes and the deformed Hankel example.

Run with Python and SymPy. No solver, file I/O or numerical thresholds.
"""

from itertools import combinations
import sympy as s

I = s.I
eye = s.eye
D = s.diag(10, 2, 1, 1, 2, 10)
U = (1, I, -1, -I)
V = tuple(t * (1 + I) / 2 for t in U)
slopes = (0, None) + U + V


def plane(t):
    E = eye(2)
    O = s.zeros(2)
    if t is None:
        return s.Matrix.vstack(O, O, E)
    return s.Matrix.vstack(E, t * E, t * t * E)


def initial():
    return (
        [
            s.diag(s.Rational(17, 2), s.Rational(1, 2)),
            s.diag(s.Rational(5, 4), s.Rational(37, 4)),
        ]
        + [eye(2) / 8] * 4
        + [eye(2) / 4] * 4
    )


def unpack(Z):
    H = Z[2:4, 2:4]
    P = Z[2:4, :2]
    Q = Z[4:, :2]
    L = Z[4:, 2:4]
    yield Z[:2, :2] - H
    yield Z[4:, 4:] - H
    for group, S, F, B in [
        (U, H, 2 * L - P, (Q + Q.H) / 2),
        (V, s.zeros(2), 2 * (P - L), (Q - Q.H) / 2),
    ]:
        for t in group:
            Y = F / t
            yield ((S + Y + Y.H + B / (t * t)) / 4).expand()


def reassemble(H):
    return sum(
        (plane(t) * X * plane(t).H for t, X in zip(slopes, H, strict=True)), s.zeros(6)
    ).expand()


def directions():
    for i in range(6):
        E = s.zeros(6)
        E[i, i] = 1
        yield E
    for i, j in combinations(range(6), 2):
        for z in [1, I]:
            E = s.zeros(6)
            E[i, j] = z
            E[j, i] = s.conjugate(z)
            yield E


def check_identity():
    assert reassemble(initial()) == D
    for Z in directions():
        H = list(unpack(Z))
        assert all(X.H == X for X in H)
        assert reassemble(H) == Z
    print("Right inverse verified on all 36 Hermitian basis directions.")


def family(m):
    h = eye(6)
    N0 = s.Matrix.vstack(h[:4, :], h[1:5, :], h[2:, :])
    E = s.zeros(12, 6)
    E[4, 4] = E[5, 5] = E[6, 0] = 1
    E[7, 1] = 2
    N = m * N0 + E
    b = s.Matrix([1, 1, -1, 1, 1, -1])
    K = m * D + b * b.T
    R = N * K * N.T
    return N, K, R


def partial_transpose(R):
    return s.Matrix(12, 12, lambda i, j: R[i // 4 * 4 + j % 4, j // 4 * 4 + i % 4])


def positive(M):
    assert M == M.H
    d = [M[:i, :i].det(method="bareiss") for i in range(1, M.rows + 1)]
    assert all(x > 0 for x in d)
    return d


def check_instance(m):
    N, K, R = family(m)
    T = partial_transpose(R)
    assert partial_transpose(T) == R
    assert R.rank() == 6
    positive(K)
    minors = positive(T)
    assert (
        s.Matrix(
            9, 16, lambda i, j: R[4 * (i // 3) + j // 4, 4 * (i % 3) + j % 4]
        ).rank()
        == 9
    )
    H = [m * h + x for h, x in zip(initial(), unpack(K - m * D), strict=True)]
    assert reassemble(H) == K
    count = 0
    restored = s.zeros(12)
    for t, X in zip(slopes, H, strict=True):
        positive(X)
        J = plane(t)
        r = X[:, 0]
        for v, w in [(r, 1 / X[0, 0]), (eye(2)[:, 1], X.det() / X[0, 0])]:
            q = (N * J * v).expand()
            assert w > 0 and q.reshape(3, 4).rank() == 2
            restored += w * q * q.H
            count += 1
    assert restored.expand() == R
    print("m", m, "trace", R.trace(), "rank 6, block span 9, PT leading minors", minors)
    print(count, "rank-two terms reconstruct R exactly")


def check_ray():
    t = s.symbols("t", real=True)
    N, K, R = family(t + 32)
    T = partial_transpose(R)
    assert T.expand() == T.T.expand()
    for i in range(1, 13):
        d = s.Poly(T[:i, :i].det(method="domain-ge"), t)
        assert d.degree() == 3 * i and min(d.all_coeffs()) > 0
    flat = s.Matrix(9, 16, lambda i, j: R[4 * (i // 3) + j // 4, 4 * (i % 3) + j % 4])
    d = s.Poly(flat[:, :9].det(method="domain-ge"), t)
    assert d.degree() == 25 and min(d.all_coeffs()) > 0
    print(
        "All m >= 32: positive PT pivots and block span 9 by shifted determinant coefficients."
    )


if __name__ == "__main__":
    check_identity()
    check_instance(32)
    check_ray()
