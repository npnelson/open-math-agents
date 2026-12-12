"""Exact algebra checks for Components.md. Run with assertions enabled."""

import sympy as sp


def pt(y):
    return sp.Matrix(12, 12, lambda i, j: y[4 * (j // 4) + i % 4, 4 * (i // 4) + j % 4])


def row_tests():
    # The extreme PPT state and unnormalized frame of TwoVectors.md.
    f = sp.Matrix(12, 6, lambda i, j: int(i // 4 + i % 4 == j))
    d = sp.Matrix([7, 0, 0, -8, 0, -30, 0, 0, 0, 0, 9, 0])
    h0, h1 = [pt(v * v.T) for v in (d, d[::-1, :])]
    x = sp.Matrix([[1, 1, 1]])
    m = sp.kronecker_product(x, sp.eye(4)) * f
    k = sp.Matrix([[1, 0], [0, 1], [-1, -1]] * 2)
    assert m.rank() == 4 and k.rank() == 2 and m * k == sp.zeros(4, 2)
    a, b = [k.T * f.T * h * f * k for h in (h0, h1)]
    assert a.det() < 0 and b.det() < 0 and (a + b).is_positive_definite
    print("Individual forms and sum on the Hankel relation plane:", a, b, a + b)
    l, z = sp.symbols("l z", real=True)
    q = f.T * (l * h0 + (1 - l) * h1) * f + z * sp.eye(6)
    border = q.row_join(m.H).col_join(m.row_join(sp.zeros(4)))
    p = sp.Poly(border.det(method="domain-ge"), z)
    assert p.degree() == 2
    check = (m * m.H).det() * (k.H * q * k).det() / (k.H * k).det()
    assert sp.cancel(p.as_expr() - check) == 0
    print("Bordered determinant:", p.as_expr())
    assert p.nth(0).subs(l, 0) < 0 and p.nth(0).subs(l, 1) < 0
    assert all(p.nth(i).subs(l, sp.Rational(1, 2)) > 0 for i in range(3))

    assert (
        p.as_expr().expand()
        == (12 * z**2 + 1936 * z - 427035 + 2019241 * l * (1 - l)).expand()
    )
    # A complex row, a nonzero threshold and a nonorthonormal basis.
    m = sp.kronecker_product(sp.Matrix([[1, sp.I, 2 - sp.I]]), sp.eye(4)) * f
    k = sp.Matrix.hstack(*m.nullspace())
    assert k.shape == (6, 2)
    v = d + (1 + sp.I) * d[::-1, :]
    q = f.H * (pt(v * v.H) - sp.eye(12) / 7) * f + z * sp.eye(6)
    border = q.row_join(m.H).col_join(m.row_join(sp.zeros(4)))
    p = sp.Poly(border.det(method="domain-ge"), z)
    check = (m * m.H).det() * (k.H * q * k).det() / (k.H * k).det()
    assert sp.cancel(p.as_expr() - check) == 0
    assert p.nth(2) == (m * m.H).det() > 0
    print("Complex row and shifted form verified.")


def contacts():
    # A triangle, for zero and for strictly negative second diagonal.
    weights = sp.Matrix([2, 1, 1]) / 4
    bs = [1, -1 + 2 * sp.I, -1 - 2 * sp.I]
    assert sp.Matrix([[1, sp.re(w), sp.im(w)] for w in bs]).det() != 0
    alpha = 2 - 3 * sp.I
    shear = sp.Matrix([[1, alpha], [0, 1]])
    for level in [0, -1]:
        total = sp.zeros(2)
        for w, p in zip(bs, weights):
            d = level - 2 * sp.re(sp.conjugate(alpha) * w)
            b = sp.Matrix([[0, w], [sp.conjugate(w), d]])
            c = (shear.H * b * shear).applyfunc(sp.expand)
            assert c == sp.Matrix([[0, w], [sp.conjugate(w), level]])
            total += p * c
        assert total == sp.diag(0, level)

    # A tetrahedron after a nonscalar positive diagonal change of frame.
    points = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    assert points.row_join(sp.ones(4, 1)).det() != 0
    for i in range(4):
        assert points.extract([j for j in range(4) if j != i], range(3)).det() != 0
    g = sp.diag(2, 3)
    total = sp.zeros(2)
    for x, y, z in points.tolist():
        a = sp.Matrix([[z, x - sp.I * y], [x + sp.I * y, -z]])
        b = g.inv() * a * g.inv()
        assert (g * g * b).trace() == 0 and g * b * g == a
        total += b
    assert total == sp.zeros(2)
    print("Triangle, zero and rank-one sums, shear and tetrahedron verified.")


if __name__ == "__main__":
    contacts()
    row_tests()
