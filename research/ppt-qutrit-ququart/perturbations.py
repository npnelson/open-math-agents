"""Search followed by exact arithmetic for 256 correlated Hankel perturbations.

The floating-point LP only proposes 36 Gaussian-integer vectors. The checks
use the inputs and the proposed vectors, never the LP weights or tolerance.
"""

from itertools import combinations, combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from flint import fmpz_mat


def hankel(seed, L=64):
    rng = np.random.default_rng(seed)
    H = np.eye(6, dtype=int)[np.add.outer(np.arange(3), np.arange(4))].reshape(12, 6)
    S = rng.integers(-1, 2, (12, 6, 2))
    return L * H + S[:, :, 0] + 1j * S[:, :, 1]


D = np.diag([10, 2, 1, 1, 2, 10])


def directions():
    P = [(0, 0, 1), (1, 0, 0)]
    for a, b in [(1, 4), (1, 2), (1, 1), (2, 1), (4, 1)]:
        for z in (1, 1j, -1, -1j):
            P.extend([(a * z, 0, -b), (a * z * (1 + 1j), 0, -b)])
    return np.array(P)


def basis(N, P):
    C = (P @ N.reshape(3, 24)).reshape(-1, 4, 6)
    ids = np.array(list(combinations(range(6), 4)))
    J = np.argmax(abs(np.linalg.det(C[:, :, ids].transpose(0, 2, 1, 3))), axis=1)
    R = ids[J]
    S = np.array([sorted(set(range(6)) - set(row)) for row in R])

    def grab(ind):
        return np.take_along_axis(C, ind[:, None, :], axis=2)

    A = grab(R)
    Z = np.zeros((len(P), 6, 2), complex)
    k = np.arange(len(P))[:, None]
    Z[k, R] = -np.linalg.solve(A, grab(S))
    Z[k, S] = np.eye(2)
    # The exact check treats all rounded entries as integer pairs.
    return np.round(Z * np.linalg.det(A)[:, None, None])


def pack(M):
    i, j = np.triu_indices(6, 1)
    return np.concatenate(
        [M.diagonal(axis1=-2, axis2=-1).real, M[..., i, j].real, M[..., i, j].imag],
        axis=-1,
    )


def rays(N):
    Z = basis(N, directions())
    V = np.array(
        [(0, 1), (1, 0)]
        + [
            (x, z * y)
            for x, y in [(1, 1), (1, 2), (2, 1)]
            for z in [1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
        ]
    )
    Q = (Z @ V.T).transpose(0, 2, 1).reshape(-1, 6)
    T = Q / np.linalg.norm(Q, axis=1)[:, None]
    M = pack(T[:, :, None] * T.conj()[:, None, :])
    res = linprog(np.zeros(len(Q)), A_eq=M.T, b_eq=pack(D), method="highs-ds")
    if not res.success:
        return None
    return Q[res.x > 0]


def split(M):
    assert np.all(np.isfinite(M)) and np.all(np.round(M) == M)
    return (
        np.vectorize(int, otypes=[object])(M.real),
        np.vectorize(int, otypes=[object])(M.imag),
    )


def integers(A):
    return fmpz_mat([[int(x) for x in row] for row in A])


def check_strict(N):
    a, b = split(N)
    E = np.array(D, dtype=object)
    real = a @ E @ a.T + b @ E @ b.T
    imag = b @ E @ a.T - a @ E @ b.T

    def pt(A):
        return A.reshape(3, 4, 3, 4).transpose(0, 3, 2, 1).reshape(12, 12)

    F, G = pt(real), pt(imag)
    assert np.array_equal(F, F.T) and np.array_equal(G, -G.T)
    H = np.block([[F, -G], [G, F]])
    for k in range(1, 25):
        assert integers(H[:k, :k]).det() > 0
    return real, imag


def modrank(A):
    B = A.copy().astype("int64") % 1009
    r = 0
    for j in range(B.shape[1]):
        sel = np.where(B[r:, j] != 0)[0]
        if len(sel) == 0:
            continue
        k = sel[0] + r
        B[[k, r]] = B[[r, k]]
        B[r] = B[r] * pow(int(B[r, j]), -1, 1009) % 1009
        B[r + 1 :] = (B[r + 1 :] - B[r + 1 :, j, None] * B[r]) % 1009
        r += 1
    return r


def check_range(N):
    # Reduction of Gaussian integers into F_1009.
    root = next(i for i in range(1, 1009) if i * i % 1009 == 1008)
    A, B = split(N)
    V = ((A + root * B) % 1009).astype("int64")
    assert modrank(V) == 6
    R, I = check_strict(N)
    M = (R + root * I) % 1009
    assert modrank(M.reshape(3, 4, 3, 4).transpose(0, 2, 1, 3).reshape(9, 16)) == 9
    V = V.reshape(3, 4, 6)
    ix = {m: i for i, m in enumerate(combinations_with_replacement(range(6), 3))}
    cols = np.array(
        [
            [ix[tuple(sorted((s, t, j)))] for s in range(6) for t in range(6)]
            for j in range(6)
        ]
    )
    rows = []
    for a, b in combinations(range(3), 2):
        for c, d in combinations(range(4), 2):
            coeff = np.outer(V[a, c], V[b, d]) - np.outer(V[a, d], V[b, c])
            for col in cols:
                row = np.zeros(56, dtype=np.int64)
                np.add.at(row, col, coeff.ravel())
                rows.append(row)
    assert modrank(np.stack(rows)) == 56


def check_ensemble(N, Q):
    assert Q is not None and Q.shape == (36, 6)
    a, b = split(N)
    x, y = split(Q)
    Rs = (a @ x.T - b @ y.T).T.reshape(36, 3, 4)
    Is = (b @ x.T + a @ y.T).T.reshape(36, 3, 4)
    # Proportional outside rows over C in each vector.
    for i, j in combinations(range(4), 2):
        for k in range(36):

            def mul(u, v):
                X, Y = Rs[k], Is[k]
                return (
                    X[0, u] * X[2, v] - Y[0, u] * Y[2, v],
                    X[0, u] * Y[2, v] + Y[0, u] * X[2, v],
                )

            assert mul(i, j) == mul(j, i)
    u = x[:, :, None] * x[:, None, :] + y[:, :, None] * y[:, None, :]
    v = y[:, :, None] * x[:, None, :] - x[:, :, None] * y[:, None, :]
    i, j = np.triu_indices(6, 1)
    W = integers(
        np.concatenate([u.diagonal(axis1=1, axis2=2), u[:, i, j], v[:, i, j]], axis=1).T
    )
    rhs = integers(np.array([10, 2, 1, 1, 2, 10] + [0] * 30)[:, None])
    p = W.solve(rhs)
    assert W * p == rhs and all(z > 0 for z in p.entries())


# Fixed at discovery using a binary search for the transition to strict PT.
# No monotonicity or assertion about an optimal scale is needed here.
LEVELS = (
    48,
    39,
    47,
    48,
    41,
    61,
    46,
    43,
    40,
    34,
    52,
    40,
    46,
    52,
    42,
    45,
    43,
    39,
    41,
    42,
    42,
    42,
    40,
    45,
    45,
    45,
    40,
    45,
    43,
    59,
    40,
    42,
    45,
    52,
    55,
    47,
    41,
    47,
    36,
    37,
    42,
    42,
    47,
    42,
    41,
    43,
    54,
    47,
    57,
    43,
    35,
    57,
    55,
    47,
    45,
    37,
    48,
    45,
    51,
    52,
    46,
    45,
    41,
    29,
    38,
    45,
    48,
    31,
    49,
    29,
    45,
    54,
    49,
    48,
    46,
    36,
    51,
    53,
    47,
    39,
    41,
    67,
    43,
    53,
    45,
    38,
    53,
    45,
    44,
    58,
    49,
    34,
    47,
    42,
    50,
    42,
    43,
    47,
    48,
    52,
    36,
    41,
    44,
    40,
    32,
    35,
    40,
    55,
    40,
    44,
    40,
    39,
    42,
    54,
    38,
    51,
    43,
    48,
    40,
    45,
    37,
    55,
    32,
    45,
    55,
    49,
    35,
    45,
    39,
    49,
    37,
    49,
    54,
    53,
    41,
    39,
    43,
    56,
    35,
    64,
    50,
    47,
    50,
    52,
    37,
    52,
    49,
    48,
    46,
    46,
    41,
    62,
    35,
    45,
    48,
    46,
    54,
    49,
    41,
    30,
    42,
    41,
    46,
    44,
    46,
    54,
    43,
    49,
    45,
    51,
    54,
    36,
    47,
    60,
    43,
    36,
    46,
    54,
    46,
    46,
    47,
    44,
    48,
    40,
    49,
    53,
    52,
    34,
    48,
    45,
    43,
    48,
    51,
    51,
    53,
    40,
    62,
    38,
    54,
    53,
    42,
    50,
    41,
    43,
    42,
    48,
    41,
    47,
    47,
    48,
    54,
    37,
    42,
    45,
    44,
    48,
    42,
    52,
    39,
    40,
    44,
    49,
    58,
    43,
    39,
    49,
    37,
    47,
    40,
    47,
    48,
    52,
    47,
    49,
    53,
    51,
    42,
    49,
    53,
    48,
    59,
    34,
    32,
    52,
    46,
    50,
    44,
    45,
    53,
    41,
    42,
    49,
    49,
    50,
    42,
    36,
)
if __name__ == "__main__":
    assert len(LEVELS) == 256
    for seed, level in enumerate(LEVELS):
        N = hankel(seed, level)
        check_range(N)
        check_ensemble(N, rays(N))
    print(
        len(LEVELS),
        "exact passes. Rank 6, strict PT, block span 9, product-free range, 36 positive rank-two terms.",
    )
