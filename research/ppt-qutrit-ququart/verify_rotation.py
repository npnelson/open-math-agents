"""Integer and rational verification of a zero of the shared-kernel equations."""

import sympy as s
from mixed_data import REAL, IMAG

DEN = 10**15
CENTER = [
    -936513627257508,
    -206610808845595,
    497616836436385,
    892034101644773,
    779181501420043,
    574903781413896,
    -334611193218299,
    -283240990704932,
    -170098288271447,
    -11041901441468,
    -360257093697466,
    233378972770901,
    -99090087091722,
    -485938445169571,
]


def poly(R, t):
    q = [t[j] + s.I * t[7 + j] for j in range(7)]
    x = s.Matrix([DEN, q[0], q[1]])
    y = s.Matrix([q[2], DEN, q[3]])
    z = s.Matrix([q[4], q[5], DEN, q[6]])
    X = s.kronecker_product(x, s.eye(4))
    Y = s.kronecker_product(y, s.eye(4))
    C = (X.H * R * Y).expand()
    w = list(C * z) + [v for j, v in enumerate(C.H * z) if j != 2]
    F = s.Matrix(w).expand()
    A, B = F.as_real_imag()
    return A.col_join(B)


def norm(X):
    return max(sum(abs(x) for x in row) for row in X.tolist())


def verify():
    N = s.Matrix(REAL) + s.I * s.Matrix(IMAG)
    R = (N * N.H).expand()
    M = max(max(abs(s.re(x)), abs(s.im(x))) for x in R)
    # Each coordinate occurs at most linearly on its own.
    t = s.Matrix(CENTER)
    f = poly(R, t)
    J = s.Matrix.hstack(*(poly(R, t + s.eye(14)[:, i]) - f for i in range(14)))
    A = J.inv()
    assert A * J == s.eye(14)
    radius = s.Rational(1, 10**11)
    assert norm(t) / DEN + radius < 1
    drift = norm(A * f) / DEN
    contraction = DEN**2 * norm(A) * 3456 * M * radius
    print(
        "Upper bounds rounded up in units of 1e-15:",
        s.ceiling(drift * DEN),
        s.ceiling(contraction * DEN),
    )
    assert drift < radius / 2 and contraction < s.Rational(1, 2)
    print("Common-kernel zero certified with radius", radius)


if __name__ == "__main__":
    verify()
