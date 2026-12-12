"""Exact algebra checks for the quotient and single-projector results."""

import sympy as sp


def pt(a, cols):
    return sp.Matrix(
        a.rows,
        a.cols,
        lambda i, j: a[cols * (j // cols) + i % cols, cols * (i // cols) + j % cols],
    )


def projected_ppt():
    # Real extreme example of TwoVectors.md and one of its certificate vectors.
    n = sp.Matrix(12, 6, lambda i, j: int(i // 4 + i % 4 == j))
    k = sp.diag(sp.Rational(85, 7), 3, 1, 1, 3, sp.Rational(85, 7))
    k[0, 3] = k[3, 0] = k[2, 5] = k[5, 2] = sp.Rational(1, 2)
    r = n * k * n.H
    h = sp.Matrix([1, 2, 1, -1, -2, -1])
    v = (n * h).reshape(3, 4)
    y = sp.Matrix([[1, 0, 0]])
    x = sp.Matrix([[1, -1, 1]])
    b = (y * v).T
    c = sp.Matrix([[-2, 1, 0, 0], [-1, 0, 1, 0], [1, 0, 0, 1]])
    assert v.rank() == 2 and x * v == sp.zeros(1, 4) and c * b == sp.zeros(3, 1)
    a = sp.kronecker_product(y.col_join(x), c)
    f = a * n
    assert f.rank() == 5 and f * h == sp.zeros(6, 1)
    s = a * r * a.H
    ps = pt(s, 3)
    assert ps == a * pt(r, 4) * a.H
    assert s.rank() == 5 and s.is_positive_semidefinite and ps.is_positive_definite
    assert s.nullspace()[0].reshape(2, 3).rank() == 2
    print(
        "Rank-two direction, kernel, support and ranks",
        s.rank(),
        ps.rank(),
        "verified.",
    )
    assert ps.det() == sp.Rational(400408839, 3136)
    print("Partial transpose determinant", ps.det())
    # Start with a product in the quotient, then adjust the discarded coordinate.
    t = sp.symbols("t")
    m = sp.kronecker_product(y - t * x, sp.eye(4)) * n
    basis = (c * m).nullspace()
    assert len(basis) == 3
    for u in basis:
        residual = m * u
        assert (residual - residual[0] * b).applyfunc(sp.cancel) == sp.zeros(4, 1)
        w = u - residual[0] * h
        assert (m * w).applyfunc(sp.cancel) == sp.zeros(4, 1)
        assert (f * w - f * u).applyfunc(sp.cancel) == sp.zeros(6, 1)
    print("Fibre lift at a symbolic slope verified.")

    # Same state, second projection. It drops two source dimensions.
    a = sp.kronecker_product(sp.eye(3)[1:, :], sp.eye(4)[1:, :])
    f = a * n
    assert f.nullspace() == [sp.eye(6)[:, i] for i in (0, 1)]
    s = a * r * a.H
    ps = pt(s, 3)
    assert s.rank() == 4 and ps.is_positive_definite
    # Remove h_1 only, then put the retained coordinates in block order.
    ids = [2, 3, 4, 5, 0]
    q = k.extract(ids, ids)
    top = q[:4, :4]
    block = q[4:, :4]
    u = sp.eye(4).col_join(block * top.inv())
    rem = q[4:, 4:] - block * top.inv() * block.H
    assert block != sp.zeros(1, 4) and rem.is_positive_definite
    assert q == u * top * u.H + sp.diag(0, 0, 0, 0, rem[0, 0])
    t, c0 = sp.symbols("t c0")
    w = sp.Matrix([c0, t**4, t**3, t**2, t, 1])
    assert (sp.Matrix([[0, 1, -t]]) * (n * w).reshape(3, 4)).applyfunc(
        sp.expand
    ) == sp.zeros(1, 4)
    print(
        "Extra kernel: ranks",
        s.rank(),
        ps.rank(),
        "and positive Schur remainder",
        rem[0, 0],
    )


def exceptional():
    # Polarization on a two-dimensional space: f(y)^* b(y)=0 at
    # four directions forces every mixed pairing to vanish.
    a, b, c, d = sp.symbols("a b c d")
    q = sp.Matrix([[a, b], [c, d]])
    ys = [sp.Matrix([1, 0]), sp.Matrix([0, 1]), sp.Matrix([1, 1]), sp.Matrix([1, sp.I])]
    eqs = [(y.H * q * y)[0] for y in ys]
    coeff, _ = sp.linear_eq_to_matrix(eqs, [a, b, c, d])
    assert coeff.rank() == 4
    # In the remaining two column coordinates, g=(1,0) and
    # f(y)=(a y1+b y2,c y1+d y2). At (d,-c) the second entry vanishes.
    y = sp.Matrix([d, -c])
    assert (q * y)[1] == 0
    print("Polarization and exceptional pencil obstruction verified.")


def classes():
    h, z, t = sp.symbols("h z t")
    normal = (1 + (h + z) * t) ** 4 / (1 + h * t) ** 3
    c2 = sp.expand(sp.series(normal, t, 0, 3).removeO()).coeff(t, 2)
    assert c2 == 6 * z**2
    # Integrate in P^1 x P^5. Four bilinear equations cut out the surface.
    euler = sp.expand(c2 * (h + z) ** 4).coeff(h, 1).coeff(z, 5)
    assert euler == 24
    print("Top Chern number on a line of row relations:", euler)


if __name__ == "__main__":
    projected_ppt()
    exceptional()
    classes()
