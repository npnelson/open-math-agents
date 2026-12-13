"""Ball certificates for six common zeros and the two kernel bases in Threshold.md."""

import numpy as np
from flint import acb, acb_mat, arb, arb_mat, ctx
from verify_birank import bounded, identity, independent, pt, star, verify_root

# Projective chart indices, followed by a complementary row index.
# The next list is coordinates times 10**14, real parts then imaginary parts.
# Finally the free column indices in the two compressed transpose kernels.
SEEDS = [
    [
        [0, 1, 3, 2],
        [
            28262073851067,
            15564452710100,
            -45673401763029,
            5882726337966,
            -33566195322022,
            19359801452575,
            -17983426618580,
            6940162299616,
            -25286864745606,
            77166733240193,
            -63900813222876,
            8796191104810,
            50757419941828,
            29801967146028,
        ],
        [[5, 6], [0, 6]],
    ],
    [
        [0, 0, 3, 2],
        [
            -31958719885346,
            43717689273822,
            56258745180037,
            12946276400179,
            -54985122940491,
            74743250616414,
            -25736956617704,
            -34137960244377,
            4620641880247,
            18248889185678,
            -31211906446778,
            -12049331106985,
            -3514536310034,
            -75203246506587,
        ],
        [[1, 6], [1, 2]],
    ],
    [
        [2, 1, 1, 0],
        [
            -64865128764078,
            -40949191428897,
            -14734105197229,
            26594352987588,
            -31682366886705,
            27135628472747,
            -39317740711275,
            30232162005412,
            36394778407237,
            -63119690352400,
            20953000592740,
            7404726888686,
            40957562372128,
            -46341499656769,
        ],
        [[2, 5], [0, 2]],
    ],
    [
        [1, 2, 2, 0],
        [
            16453091691823,
            29966568629372,
            -54047697530875,
            -27404448776360,
            52680224438358,
            3559483964542,
            26630225771110,
            27349956649522,
            80622418694386,
            13471231507041,
            47927358593874,
            -34448357693815,
            -36693902009609,
            -22585884886054,
        ],
        [[1, 6], [1, 6]],
    ],
    [
        [2, 2, 3, 1],
        [
            47236456523920,
            84422965281284,
            -91043558710711,
            -10635110998685,
            12703044635603,
            -472991274954,
            -16855854738648,
            21096029290681,
            25722619522943,
            15845808088074,
            90983059067233,
            -95009774076805,
            -73394141883876,
            -29739083587214,
        ],
        [[0, 6], [0, 5]],
    ],
    [
        [0, 2, 1, 0],
        [
            -94613265758357,
            3229325913985,
            23122996026832,
            65869025925886,
            -6911411830238,
            5911640836415,
            -47684699552453,
            30408060726553,
            -44487571893123,
            37146506693091,
            47432691670882,
            82391097236060,
            37713251661640,
            -28309251986720,
        ],
        [[1, 7], [2, 7]],
    ],
]


def chart(t, ix):
    a = [acb(u, v) for u, v in zip(t[:7], t[7:], strict=True)]

    def insert(v, i):
        return np.array(v[:i] + [acb(1)] + v[i:], dtype=object)

    return insert(a[:2], ix[0]), insert(a[2:4], ix[1]), insert(a[4:], ix[2])


def blocks(R, x, y, b):
    f = (R @ np.kron(x, b)).reshape(3, 4)
    g = (R @ np.kron(y, b)).reshape(3, 4)
    return f, g, y.conj() @ f, x.conj() @ g


def root(R, ix, coords):
    def equations(t):
        _, _, q, p = blocks(R, *chart(t, ix))
        values = list(q) + [p[i] for i in range(4) if i != ix[2]]
        return [a.real for a in values] + [a.imag for a in values]

    def jacobian(t):
        # Each individual real variable has degree at most one.
        cols = []
        for j in range(14):
            a, b = t.copy(), t.copy()
            a[j] += 1
            b[j] -= 1
            cols.append(
                [(u - v) / 2 for u, v in zip(equations(a), equations(b), strict=True)]
            )
        return arb_mat(cols).transpose()

    c = [(arb(j) / 10**14).mid() for j in coords]
    Y = jacobian(c).mid().inv().mid()
    assert bounded(Y * arb_mat([[v] for v in equations(c)]), arb("4e-11"))
    box = [v + arb(0, "1e-10") for v in c]
    assert bounded(identity(14) - Y * jacobian(box), arb("0.4"))
    return chart(box, ix)


def det(A):
    return acb_mat(A.tolist()).det()


def distinguished(R, xyz, i, free):
    x, y, b = xyz
    z = np.eye(3, dtype=object)[i]
    assert abs(det(np.stack([x, y, z]))) > 0
    f, g, _, _ = blocks(R, x, y, b)
    c, d, h, k = x.conj() @ f, y.conj() @ g, f[i], g[i]
    assert abs(det(np.stack([c, d, h, k]))) > 0
    J = np.kron(np.stack([x, y]).conj().T, np.eye(4, dtype=object))
    T = star(J) @ pt(R) @ J
    I = [u for u in range(8) if u not in free]
    P = acb_mat(T[np.ix_(I, I)].tolist())
    assert abs(P.det()) > 0
    W = np.empty((8, 2), dtype=object)
    W[free, :] = np.eye(2, dtype=object)
    W[I, :] = (-(P.inv() * acb_mat(T[np.ix_(I, free)].tolist()))).tolist()
    r, s = W[:4], W[4:]
    D = np.stack([c.conj() @ s, d.conj() @ r])
    assert abs(det(D)) > 0
    H = h.conj() @ r
    a = np.array([-H[1], H[0]], dtype=object)
    assert all(abs(v) > 0 for v in D @ a)
    return (J @ W @ a).tolist()


def verify():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    ctx.prec = 224
    F, G = verify_root()
    R = F @ star(F)
    U = G @ star(G)
    lines = [[], []]
    for ix, coords, free in SEEDS:
        x, y, b = root(R, ix, coords)
        lines[0].append(distinguished(R, (x, y, b), ix[3], free[0]))
        lines[1].append(distinguished(U, (x.conj(), y.conj(), b), ix[3], free[1]))
    print("Six transverse common zeros and both sets of local conditions verified.")
    for columns, label in zip(
        lines, ["Kernel of partial transpose", "Kernel of original state"], strict=True
    ):
        independent(columns, label)
    print("Both kernel bases verified.")


if __name__ == "__main__":
    verify()
