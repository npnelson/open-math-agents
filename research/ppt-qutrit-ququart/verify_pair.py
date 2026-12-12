"""Rigorous paired pivot checks. Run with assertions, python-flint, NumPy and SymPy."""

import numpy as np
import sympy as sp
from flint import acb, acb_mat, arb, arb_mat, ctx
from mixed_data import REAL, IMAG
from verify_mixed import unpack, partial, positive
from pair_data import SEEDS, SEPARATION


def states():
    n = sp.Matrix(12, 6, lambda i, j: int(i // 4 + i % 4 == j))
    k0 = sp.diag(10, 2, 1, 1, 2, 10)
    k = sp.diag(sp.Rational(85, 7), 3, 1, 1, 3, sp.Rational(85, 7))
    k[0, 3] = k[3, 0] = k[2, 5] = k[5, 2] = sp.Rational(1, 2)
    f = sp.Matrix(REAL) + sp.I * sp.Matrix(IMAG)
    return [n * k0 * n.H, n * k * n.H, (f * f.H).expand() / 4000000]


def exact_separation():
    w, y, z = [unpack(data, n) for data, n in zip(SEPARATION, (8, 12, 16), strict=True)]
    u = sp.kronecker_product(
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 1, 0], [0, 0, 1]]), sp.eye(4)
    )
    g = u.H * (sp.kronecker_product(sp.eye(2), w) - partial(z, 8)) * u - partial(y, 4)
    for a in (g, y, z):
        positive(a)
    return w


def balls(a):
    return np.array(
        [
            [
                acb(arb(str(z.as_real_imag()[0])), arb(str(z.as_real_imag()[1])))
                for z in row
            ]
            for row in a.tolist()
        ],
        dtype=object,
    )


def star(a):
    return a.conj().T


def eval_pair(r, t):
    coords = np.array(
        [acb(a, b) for a, b in zip(t[:16], t[16:], strict=True)], dtype=object
    )
    x, y, u, v, b = np.split(coords, [3, 6, 9, 12])
    p = np.kron(x, b)
    q = np.kron(y, b)
    a, c = r @ p, r @ q
    z = np.r_[u.conj() @ a.reshape(3, 4), v.conj() @ c.reshape(3, 4), p.conj() @ c]
    eq = [w.real for w in z] + [w.imag for w in z]
    return eq, (x, y, u, v, b, p, q, a, c)


def jac(r, t, cols):
    # The degree in each real variable is at most two, even for b.
    out = []
    for j in cols:
        a, g = t.copy(), t.copy()
        a[j] += 1
        g[j] -= 1
        out.append(
            [
                (w - z) / 2
                for w, z in zip(eval_pair(r, a)[0], eval_pair(r, g)[0], strict=True)
            ]
        )
    return arb_mat(out).transpose()


def small(a, h):
    return all(sum(abs(x) for x in row) < h for row in a.tolist())


def enclose(r, seed):
    cols = seed["active"]
    t = [arb(z) / 10**28 for z in seed["center"]]
    assert len(t) == 32 and len(set(cols)) == len(cols) == 18
    I = arb_mat([[int(i == j) for i in range(18)] for j in range(18)])
    d = jac(r, t, cols).mid().inv().mid()
    box = [a + arb(0, "1e-18") if i in cols else a for i, a in enumerate(t)]
    assert small(d * arb_mat([[x] for x in eval_pair(r, t)[0]]), arb("4e-19"))
    assert small(I - d * jac(r, box, cols), arb("0.4"))
    return eval_pair(r, box)[1]


def check(r, seed, k, margin, w=None):
    x, y, u, v, b, p, q, a, c = enclose(r, seed)
    for vector in (
        x,
        y,
        u,
        v,
        b,
        y.conj() @ a.reshape(3, 4),
        x.conj() @ c.reshape(3, 4),
    ):
        assert any(abs(z) > arb("0.0001") for z in vector)
    for t in (a, c):
        m = t.reshape(3, 4)
        assert any(
            abs(m[i, j] * m[l, h] - m[i, h] * m[l, j]) > arb("0.0001")
            for i in range(3)
            for l in range(i)
            for j in range(4)
            for h in range(j)
        )
    contractions = [i.conj() @ t.reshape(3, 4) for t in (a, c) for i in (x, y)]
    delta = abs(acb_mat(np.stack(contractions).tolist()).det())
    assert delta > arb("0.00007")
    print("Absolute contraction determinant:", delta.str(9))
    den1 = (p.conj() @ a).real
    den2 = (q.conj() @ c).real
    assert den1 > 0 and den2 > 0
    res = r - np.outer(a, a.conj()) / den1 - np.outer(c, c.conj()) / den2
    assert abs(b[k]) > arb("0.1")
    m = np.delete(np.eye(4, dtype=int).astype(object), k, axis=0)
    m[:, k] = [-z / b[k] for i, z in enumerate(b) if i != k]
    rows = np.stack([x, y]).conj()
    l = np.kron(rows, m)
    s = l @ res @ star(l)
    g = s.reshape(2, 3, 2, 3).transpose(2, 1, 0, 3).reshape(6, 6)
    for j in range(6):
        g[j, j] -= arb(margin)
        assert acb_mat(g[: j + 1, : j + 1].tolist()).det().real > 0
    print("Transverse pair. Both lifts rank two. Residual PT eigenvalues above", margin)
    if w is not None:
        t = np.kron(rows, np.eye(4, dtype=int).astype(object))
        value = np.trace(w @ t @ r @ star(t)).real
        print("Witness pairing on the unmodified projection:", value.str(10))
        assert value < -1184000


def algebra():
    # Chern numbers on CP^1 x CP^2 x CP^2 x CP^2 x CP^2
    # and on four copies of CP^2 respectively.
    x, y, u, v, b = sp.symbols("x y u v b")
    p = 36 * (x + b) ** 2 * (y + b) ** 2 * (y - x)
    tri = 36 * (x + b) ** 2 * (b - x) ** 2
    assert sp.Poly(p, x, y, b).coeff_monomial(x * y**2 * b**2) == 108
    assert sp.Poly(tri, x, b).coeff_monomial(x**2 * b**2) == -72
    assert sp.expand(sp.Poly((x - u + b) ** 4, u).nth(2) - 6 * (x + b) ** 2) == 0
    assert sp.expand(sp.Poly((y - v + b) ** 4, v).nth(2) - 6 * (y + b) ** 2) == 0
    assert sp.Poly(4 * b * p, x, y, b).coeff_monomial(x * y**2 * b**3) == 432
    # Residual for all singular contraction matrices on the central Hankel state.
    r = states()[0]
    n = sp.Matrix(12, 6, lambda i, j: int(i // 4 + i % 4 == j))
    for i in [0, 4]:
        t = r[:, i]
        r = r - t * t.H / r[i, i]
    assert r == n * sp.diag(0, 0, 1, 1, 2, 10) * n.H
    ids = [5, 6, 7, 1, 2, 3]
    g = partial(r.extract(ids, ids), 3)
    assert g.extract([1, 3], [1, 3]).det() == -1
    # Pauli commutators in the residual identity.
    sigma = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1),
    ]
    a = sp.Matrix.hstack(*sigma)
    omega = 2 * (a.H * a - sp.eye(6))
    assert omega.eigenvals() == {4: 2, -2: 4}
    for i, si in enumerate(sigma):
        for j, sj in enumerate(sigma):
            assert omega[2 * i : 2 * i + 2, 2 * j : 2 * j + 2] == si * sj - sj * si
    print("Chern coefficients, triangular obstruction and Pauli defect verified.")


def verify():
    algebra()
    ctx.prec = 256
    w = balls(exact_separation())
    for i, (r, k, m) in enumerate(
        zip(states(), (2, 3, 1), ("0.0005", "0.05", "0.0005"), strict=True)
    ):
        check(balls(r), SEEDS[i], k, m, w if i == 2 else None)


if __name__ == "__main__":
    verify()
