"""Exact identities and ball certificates for Boundary.md and RowPencil.md."""

import sympy as sp
from flint import acb, arb, arb_mat, ctx

# Six triples (Re z, Im z, real weight amplitude) scaled by 10**14.
# The final two indices per case are frozen in the contraction.
DATA = [
    [
        [
            78946227470602,
            59195637808617,
            43028492486291,
            -70763895921722,
            107676905257270,
            25041176157747,
            -27982658694558,
            42579426271746,
            53043313039480,
            -85659188636584,
            -48980953130081,
            43028492486291,
            53569441879157,
            -81513201651412,
            47386713536056,
            65322190376123,
            -99396609142433,
            24717271034616,
        ],
        [15, 16],
    ],
    [
        [
            80784105978884,
            -20909696870464,
            33255447045687,
            -174750100856417,
            157054706691929,
            4196812409901,
            -3822952464786,
            38341995453987,
            57201561405044,
            -14855375510410,
            -17944054856863,
            72934278915840,
            -135761606853087,
            -94929729273566,
            7979708361750,
            164539840834915,
            -42588553197230,
            14878124670147,
        ],
        [3, 16],
    ],
]


def pt(A):
    return sp.Matrix(12, 12, lambda i, j: A[(j // 4) * 4 + i % 4, (i // 4) * 4 + j % 4])


def blocks(A, i, j):
    return A[4 * i : 4 * i + 4, 4 * j : 4 * j + 4]


def shifts(a):
    B, C = sp.zeros(4), sp.zeros(4)
    for i, u in enumerate(a):
        B[i, i + 1] = u
        C[i + 1, i] = 1 / u
    return B, C


def exact_checks():
    N = sp.zeros(12, 6)
    for i in range(3):
        for j in range(4):
            N[4 * i + j, i + j] = 1
    Y = N * sp.diag(10, 2, 1, 1, 2, 10) * N.T
    R = pt(Y)
    assert Y.rank() == 6 and Y.trace() == 34 and pt(R) == Y
    assert all(R[:i, :i].det() > 0 for i in range(1, 13))
    assert R.extract([0, 4, 8], [0, 4, 8]) == sp.diag(10, 2, 1)
    f, g = R[:, 4], R[:, 8]
    assert f == 2 * sp.eye(12)[:, 4] + sp.eye(12)[:, 9] and g == sp.eye(12)[:, 8]
    G = pt(R - f * f.T / 2 - g * g.T)
    minor = G.extract([6, 9], [6, 9])
    assert minor == sp.Matrix([[1, 1], [1, sp.Rational(1, 2)]])
    assert minor.det() == -sp.Rational(1, 2)
    print("Ranks (12,6), positive input, residual determinant", minor.det())
    for A, h, i, j in [(R, sp.sqrt(2) / 2, 0, 2), (Y, sp.sqrt(2), 2, 0)]:
        D = blocks(A, 1, 1)
        W = sp.diag(*[1 / sp.sqrt(t) for t in D.diagonal()])
        assert W * D * W == sp.eye(4)
        B, C = shifts([1 / h, sp.S.One, h])
        assert (W * blocks(A, i, 1) * W, W * blocks(A, j, 1) * W) == (B, C)
        assert bool(1 / h < (1 + sp.sqrt(5)) / 2)
    a, b, c, z = sp.symbols("a b c z", nonzero=True)
    B, C = shifts([a, b, c])
    t = sp.Symbol("t")
    assert (B + z**2 * C).charpoly(
        t
    ).as_expr().expand() == t**4 - 3 * t**2 * z**2 + z**4
    phi = (1 + sp.sqrt(5)) / 2
    for L, sgn in [(phi, 1), (1 / phi, -1)]:
        v = sp.Matrix(
            [1, L * z / a, sgn * L * z**2 / (a * b), sgn * z**3 / (a * b * c)]
        )
        assert ((B + z**2 * C - L * z * sp.eye(4)) * v).applyfunc(
            sp.simplify
        ) == sp.zeros(4, 1)
    print(
        "Both conditional pencils, simple eigenvalues and both eigenvector families verified."
    )


def pack(M):
    return [M[i][i].real for i in range(4)] + [
        f(M[i][j])
        for f in (lambda t: t.real, lambda t: t.imag)
        for i in range(4)
        for j in range(i + 1, 4)
    ]


def system(t, h):
    phi = (1 + arb(5).sqrt()) / 2
    cols = []
    M = [[acb(-int(i == j)) for j in range(4)] for i in range(4)]
    for k in range(6):
        z = acb(t[3 * k], t[3 * k + 1])
        a = t[3 * k + 2]
        b, s = (phi * h, 1) if k < 5 else (h / phi, -1)
        v = [acb(1), b * z, s * b * z * z, s * z * z * z]
        d = [acb(0), acb(b), s * 2 * b * z, s * 3 * z * z]
        w = [a * u for u in v]
        for i in range(4):
            for j in range(4):
                M[i][j] += w[i] * w[j].conjugate()
        for r in ([a * u for u in d], [acb(0, a) * u for u in d], v):
            D = [
                [r[i] * w[j].conjugate() + w[i] * r[j].conjugate() for j in range(4)]
                for i in range(4)
            ]
            cols.append(pack(D))
    return arb_mat([[v] for v in pack(M)]), cols


def bounded(A, tol):
    return all(sum(abs(x) for x in row) < arb(tol) for row in A.tolist())


def certify(data, h):
    coords, frozen = data
    assert len(coords) == 18 and len(set(frozen)) == 2
    x = [(arb(j) / 10**14).mid() for j in coords]

    def compute(t):
        f, cols = system(t, h)
        return f, arb_mat(
            [c for i, c in enumerate(cols) if i not in frozen]
        ).transpose()

    f, J = compute(x)
    K = J.mid().inv().mid()
    assert bounded(K * f, "4e-11")
    box = [y if i in frozen else y + arb(0, "1e-10") for i, y in enumerate(x)]
    for k in range(6):
        assert abs(acb(box[3 * k], box[3 * k + 1])) > 0 and box[3 * k + 2] > 0
    _, A = compute(box)
    I = arb_mat([[int(i == j) for i in range(16)] for j in range(16)])
    assert bounded(I - K * A, "0.4")
    print(
        "Six positive frame terms and nonsingular 16 x 16 derivative verified for h =",
        h,
    )


def cubic_checks():
    s, t = sp.symbols("s t")
    v = sp.Matrix([1, 3, -1, 2])
    for j in range(3):
        F = sp.zeros(12, 6)
        for i in range(3):
            for k in range(4):
                F[4 * i + k, i + k] = 32
        if j >= 1:
            F[4, 4] = 1
        if j == 2:
            F[5, 5] = 1
            F[6, 0] = 1
            F[7, 1] = 2
        A = pt(F * sp.diag(10, 2, 1, 1, 2, 10) * F.T)
        assert all(A[:i, :i].det() > 0 for i in range(1, 13))
        L = s * F[4:8, :] + t * F[8:12, :]
        M = L[:, 4:]
        g = sp.gcd_list(
            [M.extract([a, b], [0, 1]).det() for a in range(4) for b in range(a + 1, 4)]
        )
        assert sp.cancel(g / t ** (2 - j)).is_number and g != 0
        V = sp.Matrix.hstack(v, M)
        W = L[:, :4] * v
        P = sp.cancel(sp.Matrix.hstack(V, W).det() / g)
        print("Reduced polynomial", P)
        V = V.subs(t, 1)
        W = W.subs(t, 1)
        p = sp.Poly(P.subs(t, 1), s, domain=sp.QQ)
        assert p.degree() == j + 1 and sp.gcd(p, p.diff()).degree() == 0
        for delete in range(4):
            I = [a for a in range(4) if a != delete]
            T = V.extract(I, [0, 1, 2])
            if sp.gcd(sp.Poly(T.det(), s, domain=sp.QQ), p).degree() == 0:
                break
        else:
            raise AssertionError("no uniform minor")
        y = -T.adjugate() * W.extract(I, [0])
        assert all(sp.rem(f, p.as_expr(), s) == 0 for f in V * y + T.det() * W)
        print("PPT rank six, reduced degree", p.degree(), "and all lifts verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    ctx.prec = 192
    exact_checks()
    certify(DATA[0], arb(2).sqrt() / 2)
    certify(DATA[1], arb(2).sqrt())

    cubic_checks()
