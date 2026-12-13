"""Exact rank-six obstruction for InvertibleRelation.md, using SymPy."""

from itertools import combinations

import sympy as s

assert __debug__
A0, B0 = s.zeros(4, 6), s.zeros(4, 6)
C = s.eye(4).row_join(s.zeros(4, 2))
A0[0, 3] = A0[2, 2] = B0[1, 3] = B0[3, 2] = 1
F0 = A0.col_join(B0).col_join(C)
a, b, x, y, u, v = s.symbols("a b x y u v")
T = (F0*s.Matrix([a, b, x, y, u, v])).reshape(3, 4)
assert s.expand(T[:, [0, 1, 2]].det() + x*y*(a-y)) == 0
assert s.expand(T[:, [0, 1, 3]].det() + y*(b*x-y**2)) == 0

N = 10**6
S = s.zeros(12)
for i, j in [(2, 1), (3, 4), (9, 11), (8, 6), (3, 11), (2, 6)]:
    S[i, j], S[j, i] = 1, -1
Q = (N*s.eye(12)-S)*(N*s.eye(12)+S).inv()
assert Q*Q.T == s.eye(12)
P = A0.row_join(B0)*Q
A, B = P[:, :6], P[:, 6:]
F = A.col_join(B).col_join(C)
assert A*A.T + B*B.T == C*C.T == s.eye(4)
assert F.rank() == 6
eps = s.Rational(1, 100000)
assert (F-F0).norm()**2 < eps**2 and 36*eps*6**3 < 1
blocks = s.Matrix([(U*V.T).reshape(1, 16).tolist()[0] for U in (A, B, C) for V in (A, B, C)])
assert blocks.rank() == 8
R = F*F.T
pt = s.Matrix(12, 12, lambda i, j: R[j // 4 * 4 + i % 4, i // 4 * 4 + j % 4])
assert pt.extract([1, 4], [1, 4]).det() < 0

p = 1009
assert s.isprime(p)


def reduce_mod(matrix):
    return matrix.applyfunc(lambda r: int(r.p)*pow(int(r.q), -1, p) % p)


X, Y = reduce_mod(A), reduce_mod(B)
columns = list(combinations(range(6), 4))
rows = []
for i in range(5):
    for j in range(5-i):
        M = C + i*X + j*Y
        rows.append([int(M[:, idx].det(method="domain-ge")) % p for idx in columns])
assert int(s.Matrix(rows).det(method="domain-ge")) % p == 688
print("Verified both cubic minors and the strict error bound.")
print("Rank 6, block span 8, nonsingular relation, product-free kernel, NPT.")
print("Quartic evaluation determinant is 688 modulo 1009.")
