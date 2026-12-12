"""Two transverse incidences of opposite signs in the rank (6,10) limit."""

import numpy as np
from flint import acb, acb_mat, arb, arb_mat, ctx
from verify_birank import bounded, identity, independent, pt, star, verify_root

CENTERS = [
    [
        510641188822,
        1046340906238,
        567479945188,
        255139569244,
        1248641728374,
        739647802020,
        -1194897108781,
        475398673597,
        2848676753807,
        2836476492931,
        -137594010403,
        -330931674527,
        -774221110929,
        235496776515,
        -895276724146,
        -314703917949,
    ],
    [
        274847824435,
        -284950749866,
        -191650851045,
        -512135526924,
        201271998338,
        471790668795,
        148664136757,
        866415445237,
        93348218553,
        121535803338,
        -160103469452,
        -237158896828,
        -265995657223,
        365033100832,
        495215615667,
        -448216312962,
    ],
]
DEN = 10**12


def kernel_frame(G):
    W = np.hstack([G, np.eye(12, dtype=object)[:, 6:10]])
    A = acb_mat(W.tolist())
    T = A.conjugate().transpose()
    P = acb_mat(identity(12)) - A * (T * A).inv() * T
    L = np.array(P.tolist(), dtype=object)[:, :2]
    independent(L.T.tolist(), "Limit kernel")
    return L


def evaluate(F, L, u):
    z = [acb(a, b) for a, b in zip(u[:8], u[8:], strict=True)]
    x, y = z[:2]
    q = np.array([acb(1), *z[2:7]], dtype=object)
    V = (F @ q).reshape(3, 4)
    D = (L[:, 0].conj() + z[7] * L[:, 1].conj()).reshape(3, 4).T
    P = np.array([[-x, -y], [acb(1), acb(0)], [acb(0), acb(1)]], dtype=object)
    out = list(V[0] + x * V[1] + y * V[2]) + list((V[1:] @ D @ P.conj()).ravel())
    return [a.real for a in out] + [a.imag for a in out], V.ravel()


def jac(F, L, u):
    # The polynomial has degree at most one in each separate input.
    cols = []
    for i in range(16):
        a, b = u.copy(), u.copy()
        a[i] += 1
        b[i] -= 1
        f, _ = evaluate(F, L, a)
        g, _ = evaluate(F, L, b)
        cols.append([(p - q) / 2 for p, q in zip(f, g, strict=True)])
    return arb_mat(cols).transpose()


def check(F, L, center, sign):
    c = [arb(a) / DEN for a in center]
    f, _ = evaluate(F, L, c)
    A = jac(F, L, c).mid().inv().mid()
    radius = arb("1e-7")
    box = [x + arb(0, "1e-7") for x in c]
    assert bounded(A * arb_mat([[x] for x in f]), radius / 2)
    assert bounded(identity(16) - A * jac(F, L, box), arb("0.5"))
    _, v = evaluate(F, L, box)
    B = star(L) @ pt(np.outer(v, v.conj())) @ L
    norm2 = (v.conj() @ v).real
    tr = (B[0, 0] + B[1, 1]).real / norm2
    assert norm2 > 0 and sign * tr > arb("0.02")
    print("Certified transverse zero, signed trace in this frame:", tr.str(9))


def verify():
    ctx.prec = 224
    F, G = verify_root()
    L = kernel_frame(G)
    for c, s in zip(CENTERS, [-1, 1], strict=True):
        check(F, L, c, s)


if __name__ == "__main__":
    verify()
