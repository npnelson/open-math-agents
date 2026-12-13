"""Exact identities for ThreeRays.md. Run with assertions enabled and SymPy."""

import sympy as s

assert __debug__
a, b, x, y, c, d, z, eps = s.symbols("a b x y c d z eps", real=True)
k = s.Rational(6, 5)
B = s.diag(1, s.Rational(6, 7))
K = s.diag(10, 2, 1, s.Rational(6, 7), 2, 10)
h = s.Matrix([a, b, x, y, c, d])
N = s.Matrix(12, 6, lambda i, j: int(i // 4 + i % 4 == j))
R = N * K * N.T
pt = s.Matrix(12, 12, lambda i, j: R[j // 4 * 4 + i % 4, i // 4 * 4 + j % 4])
assert R.rank() == 6 and pt == pt.T
assert [pt[:i, :i].det() for i in range(1, 13)] == [
    10, 20, 20, s.Rational(120, 7), s.Rational(240, 7), s.Rational(144, 7),
    s.Rational(360, 49), s.Rational(22320, 2401), s.Rational(22320, 2401),
    s.Rational(55800, 16807), s.Rational(3227100, 823543), s.Rational(429849720, 40353607)
]
cost = s.Matrix([a + x, b - y, d - y - k*(c+x), c - x - 2*k*y]).jacobian(h)
assert cost[:, [0, 1, 4, 5]].det() != 0
budget = s.trace(s.diag(1, 1, 1, eps) * cost * K * cost.T)
M = 4*(1 + k**2*B[1, 1])
assert s.expand(budget - eps*M - budget.subs(eps, 0) + eps) == 0
v = s.Matrix([-x, y, x, y, z - x, y + k*z])
w = z - 2*x - 2*k*y
assert (cost * v - s.Matrix([0, 0, 0, w])).applyfunc(s.expand).is_zero_matrix
V = (N * v).reshape(3, 4)
minors = s.Matrix([V[:, [i for i in range(4) if i != j]].det() for j in range(4)])
line = s.Matrix([V[[0, 2], [i, j]].det() for i in range(4) for j in range(i+1, 4)])
# Three pairwise products span the line minors. The full minors span their
# multiples by w and one additional cubic.
def coeffs(polys, degree):
    monomials = [x**i*y**j*z**(degree-i-j) for i in range(degree+1) for j in range(degree+1-i)]
    return s.Matrix([[s.Poly(p, x, y, z).coeff_monomial(m) for m in monomials] for p in polys])


uv = s.Matrix([x*y, x*z, y*z])
assert coeffs(line, 2).rank() == coeffs(line.col_join(uv), 2).rank() == 3
assert coeffs(minors, 3).rank() == coeffs(minors.col_join(w*uv), 3).rank() == 4
plane = minors.subs(z, 2*x + 2*k*y)
poly = (x + 2*y)*(5*x**2 - 4*x*y + 3*y**2)
assert (25*plane - s.Matrix([-12, 10, -12, -10])*poly).applyfunc(s.expand).is_zero_matrix
slopes = [-s.Rational(1, 2), (2 + s.I*s.sqrt(11))/3, (2 - s.I*s.sqrt(11))/3]
weights = [s.Rational(4, 7), s.Rational(3, 14), s.Rational(3, 14)]
pivots = [s.Matrix([1, t]) for t in slopes]
assert (sum((p*u*u.H for p, u in zip(weights, pivots)), s.zeros(2)) - B).applyfunc(s.expand).is_zero_matrix
for i, t in enumerate(slopes):
    for other in slopes[:i]:
        assert s.simplify(s.im(t*s.conjugate(other))) != 0
for ray in list(s.eye(3).columnspace()) + [s.Matrix([1, t, 2 + 2*k*t]) for t in slopes]:
    point = dict(zip([x, y, z], ray))
    assert minors.subs(point).applyfunc(s.expand).is_zero_matrix
    assert minors.jacobian([x, y, z]).subs(point).applyfunc(s.expand).rank() == 2
    if ray in s.eye(3).columnspace():
        assert line.subs(point).is_zero_matrix and w.subs(point) != 0
        assert line.jacobian([x, y, z]).subs(point).rank() == 2
    else:
        assert s.expand(w.subs(point)) == 0 and not line.subs(point).is_zero_matrix
print("Verified rank, strict PPT, budget, minors, six transverse rays and pivot weights.")
print("beta =", budget, "M =", M)

# EqualRows.md. Both the test and the perturbation theorem concern 3 x 4.
I, O = s.eye(2), s.zeros(2)
X, Z = s.Matrix([[0, 1], [1, 0]]), s.diag(1, -1)
F = s.BlockMatrix([[I, O, O], [O, I, O], [O, I, O], [O, O, I],
                   [O, O, X], [Z, O, O]]).as_explicit()
S = F*F.T
Spt = s.Matrix(12, 12, lambda i, j: S[j // 4 * 4 + i % 4, i // 4 * 4 + j % 4])
assert S[:4, :4] == S[4:8, 4:8] == s.eye(4)
assert (X*Z - Z*X).det() == 4
for matrix in (S, Spt):
    assert matrix == matrix.T and matrix.trace() == 12
    assert matrix**2 == 2*matrix and matrix.rank() == 6
print("Verified the equal-row example at ranks (6, 6) and the invertible commutator.")
