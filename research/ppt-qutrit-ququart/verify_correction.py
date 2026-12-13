"""Exact checks for the single-correction bounds. Requires SymPy."""

from sympy import I, Matrix, Rational, diag, eye, expand, factor, symbols

import verify_row_covariances as old


def positive(A):
    assert A == A.H
    for i in range(1, A.rows + 1):
        assert A[:i, :i].det(method="domain-ge") > 0


def hankel():
    N = eye(6)[[i+j for i in range(3) for j in range(4)], :]
    K = diag(10, 2, 1, 1, 2, 10)
    R = N*K*N.H
    Y = Matrix(12, 12, lambda i, j: R[4*(j//4)+i%4, 4*(i//4)+j%4])
    positive(Y)
    assert R.rank() == 6
    a, b, x, y, c, d = symbols("a b x y c d")
    A = (N*Matrix([a, b, x, y, c, d])).reshape(3, 4)
    assert expand(A[:, :3].det() - (a*(x*c-y**2) - b*b*c + 2*b*x*y - x**3)) == 0
    assert expand(A[:, 1:].det() - (d*(b*y-x*x) - b*c*c + 2*x*c*y - y**3)) == 0
    for t in (1, -1):
        q = Matrix([-1, 0, 1, t, 0, -t])
        assert (N*q).reshape(3, 4).rank() == 2
        assert (N*q).reshape(3, 4)[[0, 2], :].rank() == 2
    r, s, u = symbols("r s u", positive=True)
    assert expand((r**2*s+u)*(s+r**2*u)
                  - r**2*(s+u)**2 - (1-r**2)**2*s*u) == 0
    # In the limiting calculation put w = u + v**2,
    # u = 1/w**3 and z = 1/w**2 at a stationary point.
    w = symbols("w", positive=True)
    v2 = w - w**-3
    stationary = 2 - w**-6 - w**-2 - 4*v2*w**-3
    assert expand(stationary - (3*w**-6 - 5*w**-2 + 2)) == 0
    assert expand(8*v2*w**-6 - 8*w**-5*(1-w**-4)) == 0
    z = symbols("z")
    assert factor(3*z**3-5*z+2) == (z-1)*(3*z*z+3*z-2)
    print("Hankel PPT, both minors, two external rays and scalar identities verified.")


def two_term():
    # Preserve the unwhitened units of the earlier certificate.
    old.check_state()
    old.check_line()
    H, K, N = old.H, old.K, old.N
    W = [0, 1, 4, 5]
    P = H[W, W]
    positive(P)
    R = H[W, :]
    C = (R.H*P.inv()*R).expand()
    assert (C-H)[W, :].is_zero_matrix
    B = K[2:4, 2:4]
    budget = (K*C).trace().expand()
    assert budget > 0 and ((K*H).trace().expand() < 0)

    # On the tested line use a = z b and c = b / z.
    z = 3*I/5
    L = Matrix.vstack(z*eye(2), eye(2), eye(2)/z)
    V = 16*N[:4, :] + (15-26*I)*N[4:8, :] + 20*N[8:, :]
    M = eye(6)[:, 2:4]
    X = V[:, W]
    assert X.det(method="domain-ge") != 0
    M = (M - eye(6)[:, W]*X.inv()*V[:, 2:4]).expand()
    assert (V*M).expand().is_zero_matrix
    assert M[2:4, :] == eye(2)
    A = (M.H*C*M).expand()
    D = (L.H*C*L).expand()
    # Cost is tr(B D) plus a generalized Rayleigh quotient.
    t = Rational(27, 50)*budget - (B*D).trace().expand()
    assert (A-D-t*B.inv()).expand().det(method="domain-ge") < 0
    print("A two-vector frame costs less than 27/50 of budget.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    hankel()
    two_term()
