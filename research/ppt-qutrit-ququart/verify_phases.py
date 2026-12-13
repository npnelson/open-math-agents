"""Exact examples for the two-phase PPT bound. Run with assertions enabled."""

from itertools import combinations
from math import lcm

from sympy import I, Matrix, Rational, diag, eye, expand, simplify, sqrt, zeros
from sympy.polys.matrices import DomainMatrix

import verify_row_covariances as old


def pos(M):
    assert M == M.H
    assert all(M[:i, :i].det(method="domain-ge") > 0 for i in range(1, M.rows + 1))


def stack(*blocks):
    return Matrix.vstack(*blocks)


def four_terms():
    phases = [1, (1+I)/sqrt(2), I, (-1+I)/sqrt(2)]
    radii = [1, 1, 2, 2]
    d = [Matrix([1, I**k])/2 for k in range(4)]
    W = Matrix.hstack(*(stack(r*v, v/r) for v, r in zip(d, radii)))
    assert W.det() != 0
    assert sum((v*v.H for v in d), zeros(2)) == eye(2)
    U = stack(*(p*v.H for p, v in zip(phases, d)))
    V = stack(*(p.conjugate()*v.H for p, v in zip(phases, d)))
    assert (U.H*U).expand() == (V.H*V).expand() == eye(2)
    assert (U.H*V).expand() == Matrix([[0, 0], [1, 0]])
    # Both column matrices above omit the same left unitary.
    slopes = [p*r for p, r in zip(phases, radii)] + [3, 4]
    d.extend([Matrix([1, 2]), Matrix([1, 3])])
    columns = Matrix.hstack(*(stack(z*v, v) for z, v in zip(slopes, d)))
    for j in combinations(range(6), 4):
        assert simplify(columns[:, list(j)].det(method="domain-ge")) != 0
    assert len(set(slopes)) == 6
    coord = Matrix.hstack(*(stack(z*v, v, v/z) for z, v in zip(slopes, d)))
    assert simplify(coord.det(method="domain-ge")) != 0
    print("Nilpotent overlap and six-product extension verified.")


def full_matching():
    # First and third Hankel rows in TwoVectors.md.
    A = diag(Rational(85, 7), 3)
    D = diag(3, Rational(85, 7))
    B = eye(2)
    M = A.row_join(B).col_join(B.row_join(D))
    X = Matrix([[0, Rational(1, 2)], [0, 0]])
    Y = X.H
    Z = stack(X, Y.H)
    Zs = stack(X.H, Y)
    for p in (1, I):
        J = (p.conjugate()*Z+p*Zs)/2
        pos((M-4*J*J.H).expand())
    pos(A-B)
    pos(D-B)
    print("Both strict phase inequalities and radial slack verified.")



# Each row encodes complex u,v,d_0,d_1 in successive real/imaginary pairs.
ON_LINE = [
    [-3677, -6447, -6494, 7608, 152, 17, -1594, -36],
    [-3682, -6438, -6497, 7602, 151, 15, -1588, -32],
    [-3682, -6440, -6494, 7605, 150, 13, -1591, -34],
    [-63, 9999, 5944, 2853, -163, -28, -55, -73],
    [-63, 10001, 5945, 2852, -160, -25, -54, -67],
    [-58, 9999, 5947, 2848, -160, -24, -51, -68],
    [-1110, -4651, -5587, 8295, 7, 33, -15, -20],
    [-1109, -4651, -5588, 8294, 9, 33, -15, -19],
    [-1108, -4655, -5587, 8293, 12, 31, -16, -18],
    [144, 9998, -3126, 954, -467, 165, 162, -333],
    [147, 9998, -3121, 956, -465, 171, 163, -329],
    [143, 9995, -3128, 957, -466, 165, 159, -328],
    [143, 9993, -3130, 954, -466, 169, 163, -332],
    [339, 2619, 9214, 3881, 150, 340, -92, -78],
    [342, 2615, 9213, 3884, 150, 340, -96, -84],
    [336, 2621, 9218, 3879, 148, 341, -98, -83],
    [338, 2617, 9217, 3884, 148, 341, -97, -76],
    [9882, 1529, 5645, -836, -2112, 775, -899, -1084],
    [9882, 1528, 5646, -834, -2118, 770, -902, -1079],
    [9880, 1523, 5639, -835, -2113, 770, -907, -1082],
    [9885, 1525, 5640, -830, -2111, 771, -901, -1073],
    [7662, 6425, 2677, -3832, -6773, 2167, -2143, -134],
    [7658, 6427, 2678, -3834, -6780, 2165, -2139, -130],
    [-9080, 1839, -2326, -9727, 95, 35, 171, 45],
    [-9084, 1846, -2322, -9722, 97, 34, 167, 44],
    [-9084, 1844, -2326, -9727, 97, 30, 171, 43],
    [-9086, 1843, -2319, -9724, 90, 35, 169, 41],
]


def projected(H):
    # Discard only the outer a,c block and its adjoint.
    pairs = [expand(H[i, j]).as_real_imag() for i in range(6)
             for j in range(i) if i < 4 or j >= 2]
    return Matrix([expand(H[i, i]) for i in range(6)]
                  + [value for pair in pairs for value in pair])


def repair():
    old.check_state()
    old.check_line()
    K, N, H = old.K, old.N, old.H
    G = diag(K[:2, :2], K[2:4, 2:4], K[4:, 4:])
    g = (G*H).trace().expand()
    h = ((G-K)*H).trace().expand()
    assert 0 < g < Rational(999, 1000)*h
    print("On-line correlation retention strictly below 999/1000.")

    M = -I*N[:4, :] - N[4:8, :] + 4*N[8:, :]
    q = Matrix([100000, 0, 39189-23777*I, 0, 0, 0])
    free = [1, 3, 4, 5]
    A = M[:, free]
    det = A.det(method="domain-ge")
    assert det != 0
    rhs = -M*q
    q = det*q
    for j in free:
        B = A.copy()
        B[:, free.index(j)] = rhs
        q[j] = B.det(method="domain-ge")
    assert (M*q).expand().is_zero_matrix
    assert (N*q).reshape(3, 4)[:2, :].rank() == 2
    assert (q.H*H*q)[0].expand() < 0
    generators = [q]
    for row in ON_LINE:
        u, v, a, b = [row[i]+I*row[i+1] for i in (0, 2, 4, 6)]
        d = Matrix([a, b])
        generators.append(stack(u*u*d, u*v*d, v*v*d).expand())
    L = Matrix.hstack(*(projected(w*w.H) for w in generators))
    assert L.shape == (28, 28)
    target = projected(K)
    den = lcm(*(int(c.q) for c in target))
    V = DomainMatrix.from_Matrix(L)
    U = DomainMatrix.from_Matrix(den*target)
    numer, scale = V.solve_den(U)
    assert scale and all(x*int(scale) > 0 for x in numer.to_Matrix())
    assert L*numer.to_Matrix() == int(scale)*den*target
    print("One off-line vector and 27 on-line vectors, independent and positive.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    four_terms()
    full_matching()
    repair()
