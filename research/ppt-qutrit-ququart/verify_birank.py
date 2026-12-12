"""Rigorous real and complex ball checks for the rank (6,6) construction."""

from itertools import combinations, combinations_with_replacement
import numpy as np
from flint import acb, acb_mat, arb, arb_mat, ctx
from birank_data import DEN, CENTER, PIVOTS


def star(M):
    return M.T.conj()


def pt(R):
    return R.reshape(3, 4, 3, 4).transpose(2, 1, 0, 3).reshape(12, 12)


def reductions(R):
    T = R.reshape(3, 4, 3, 4)
    return np.trace(T, axis1=1, axis2=3), np.trace(T, axis1=0, axis2=2)


def pack(M):
    return [x.real for x in M.diagonal()] + [
        p
        for i, j in combinations(range(len(M)), 2)
        for p in [M[i, j].real, M[i, j].imag]
    ]


def rank_eq(F, pivots, check=False):
    result = []
    for M, ((a, b), (i, j)) in zip(F.T.reshape(6, 3, 4), pivots, strict=True):
        d = M[a, i] * M[b, j] - M[a, j] * M[b, i]
        if check:
            assert abs(d) > 0
        c = 3 - a - b
        for k in range(4):
            if k in (i, j):
                continue
            e = (
                d * M[c, k]
                - M[c, i] * (M[a, k] * M[b, j] - M[a, j] * M[b, k])
                - M[c, j] * (M[a, i] * M[b, k] - M[a, k] * M[b, i])
            )
            result.extend((e.real, e.imag))
    return result


def factors(z):
    w = np.array(
        [acb(a, b) for a, b in zip(z[:144], z[144:], strict=True)], dtype=object
    )
    return w.reshape(2, 12, 6)


def equations(z):
    F, G = factors(z)
    R = F @ star(F)
    A, B = reductions(R)
    A -= 4 * np.eye(3, dtype=object)
    B -= 3 * np.eye(4, dtype=object)
    # Drop one diagonal equation because the two traces agree.
    return (
        pack(R - pt(G @ star(G)))
        + pack(A)
        + pack(B)[1:]
        + rank_eq(F, PIVOTS[:6])
        + rank_eq(G, PIVOTS[6:])
    )


def jacobian(z):
    cols = []
    for j in range(len(z)):
        a, b = z.copy(), z.copy()
        a[j] += 1
        b[j] -= 1
        cols.append(
            [(s - t) / 2 for s, t in zip(equations(a), equations(b), strict=True)]
        )
    return arb_mat(cols).transpose()


def identity(n):
    return arb_mat(np.eye(n, dtype=object).tolist())


def bounded(A, limit):
    return all(sum(abs(x) for x in row) < limit for row in A.tolist())


def verify_root():
    src = np.array(CENTER, dtype=object).reshape(4, 72)
    z = [arb(v) / DEN for v in src[[0, 2, 1, 3]].ravel()]
    J = jacobian(z)
    assert (J.nrows(), J.ncols()) == (216, 288)
    Y = (J.transpose() * (J * J.transpose()).inv()).mid()
    assert bounded(Y, 1000)
    delta = Y * arb_mat([[x] for x in equations(z)])
    c = [(x - y).mid() for x, y in zip(z, delta.entries(), strict=True)]
    assert all(abs(a - b) < arb("1e-10") for a, b in zip(c, z, strict=True))
    assert all(abs(x) < arb("1e-21") for x in equations(c))
    box = [v + arb(0, "1e-16") for v in c]
    assert bounded(identity(216) - jacobian(box) * Y, arb("0.5"))
    print("216 simultaneous real equations, contraction verified.")
    return factors(box)


def independent(columns, name):
    M = acb_mat(columns).transpose()
    assert M.ncols() == len(columns) and M.nrows() >= M.ncols()
    L = M.mid()
    T = L.conjugate().transpose()
    Y = ((T * L).inv() * T).mid()
    I = acb_mat(identity(len(columns)))
    assert bounded(I - Y * M, arb("0.5")), name
    print(name, M.ncols(), "independent columns.")


def regular(F, pivots):
    rank_eq(F, pivots, True)

    def derivative(V):
        vals = [rank_eq(F + h * V, pivots) for h in (1, -1, arb("0.5"), arb("-0.5"))]
        return [(8 * (c - d) - (a - b)) / 6 for a, b, c, d in zip(*vals, strict=True)]

    rows = []
    for i, j in combinations(range(6), 2):
        for u in (acb(1), acb(0, 1)):
            V = F * 0
            V[:, j] = F[:, i] * u
            V[:, i] = F[:, j] * (-u.conjugate())
            rows.append(derivative(V))
    independent([list(c) for c in zip(*rows, strict=True)], "Rotation derivative")


def product_tests(F):
    # No products in the kernel. Evaluate the quartic minors at 15 points.
    V = F.reshape(3, 4, 6)
    Z = []
    cols = list(combinations(range(6), 4))
    for a in range(5):
        for b in range(5 - a):
            T = a * V[0] + b * V[1] + (4 - a - b) * V[2]
            Z.append([acb_mat(T[:, t].tolist()).det() for t in cols])
    independent(Z, "Maximal minors")
    # No products in the range. The cubics obtained by multiplying
    # the 2x2 minors by each variable span all degree-3 monomials.
    ix = {t: i for i, t in enumerate(combinations_with_replacement(range(6), 3))}
    rows = []
    for a, b in combinations(range(3), 2):
        for c, d in combinations(range(4), 2):
            Q = np.outer(V[a, c], V[b, d]) - np.outer(V[a, d], V[b, c])
            for k in range(6):
                h = [acb(0)] * 56
                for i in range(6):
                    for j in range(6):
                        h[ix[tuple(sorted((i, j, k)))]] += Q[i, j]
                rows.append(h)
    independent([list(c) for c in zip(*rows, strict=True)], "Cubic coefficients")


def support(F):
    return [np.outer(x, y.conj()) for x in F.T for y in F.T]


def asymmetry(R):
    A, B = reductions(R @ R)
    C, D = reductions(R @ R @ R)
    for P, Q in ((A, C), (B, D)):
        n = len(P)
        I = np.eye(n, dtype=object)
        M = np.vstack([np.kron(T, I) - np.kron(I, T.T) for T in (P, Q)])
        independent(M.T[:-1].tolist(), "Local commutators")


def extended_supports(F, G):
    # Nested flags, so only nine boundary pairs need explicit checking.
    A = np.hstack([F, np.eye(12, dtype=object)[:, :6]])
    B = np.hstack([G, np.eye(12, dtype=object)[:, 6:]])
    independent(A.T.tolist(), "First flag")
    independent(B.T.tolist(), "Second flag")
    pairs = {(r, s) for r in range(6, 13) for s in range(6, 13)}
    small = {(r, s) for r, s in pairs if r * r + s * s <= 145}
    large = pairs - small
    top = sorted(
        (r, s) for r, s in small if (r + 1, s) not in small and (r, s + 1) not in small
    )
    bottom = sorted(
        (r, s) for r, s in large if (r - 1, s) not in large and (r, s - 1) not in large
    )
    assert (len(small), len(large), len(top), len(bottom)) == (17, 32, 4, 5)
    for r, s in top + bottom:
        bb = support(B[:, :s])
        # Discard the diagonal term for original column number six.
        del bb[5 * s + 5]
        columns = [v.ravel().tolist() for v in support(A[:, :r]) + [pt(w) for w in bb]]
        if (r, s) in large:
            columns = [list(c) for c in zip(*columns, strict=True)]
        independent(columns, f"Supports ({r},{s})")
    print("All 49 ordered rank pairs covered.")


def spectra(F, G):
    def powers(X):
        R = X @ star(X)
        return [np.linalg.matrix_power(R, k) for k in range(1, 6)]

    def trace_products(P, X):
        return [sum((A.T * X).ravel()).real for A in P]

    def simple(V):
        X = star(V) @ V
        independent(
            [np.linalg.matrix_power(X, j).ravel().tolist() for j in range(6)],
            "Positive spectrum",
        )

    simple(F)
    simple(G)
    P = powers(F)
    Q = powers(G)[1:]
    rows = []
    for K in (F, G):
        for idx in range(72):
            for u in [acb(1), acb(0, 1)]:
                Z = K * 0
                Z.ravel()[idx] = u
                d = Z @ star(K) + K @ star(Z)
                X, Y = (d, d * 0) if K is F else (d * 0, d)
                A, B = reductions(X)
                rows.append(
                    pack(X - pt(Y))
                    + pack(A)
                    + pack(B)[1:]
                    + trace_products(P, X)
                    + trace_products(Q, Y)
                )
    independent(
        [list(c) for c in zip(*rows, strict=True)], "Spectra and transversality"
    )


def verify():
    ctx.prec = 224
    F, G = verify_root()
    for factor, pivots in [(F, PIVOTS[:6]), (G, PIVOTS[6:])]:
        independent(factor.T.tolist(), "Factor")
        regular(factor, pivots)
        product_tests(factor)
        R = factor @ star(factor)
        independent(
            R.reshape(3, 4, 3, 4).transpose(0, 2, 1, 3).reshape(9, 16).tolist(),
            "Row blocks",
        )
    independent(
        [v.ravel().tolist() for v in support(F) + [pt(w) for w in support(G)[:-1]]],
        "PPT support",
    )
    asymmetry(F @ star(F))
    print("All rank (6,6) checks passed.")
    spectra(F, G)
    extended_supports(F, G)


if __name__ == "__main__":
    verify()
