"""Exact symbolic checks for the continuous two-vector theorem in TwoRelations.md."""

import sympy as s

a, b, u, v, q = s.symbols("a b u v q", real=True)
p = u + s.I * v
pc = u - s.I * v
r, d, e, y, l, z = s.symbols("r d e y l z", real=True)
m = l * l - l - 1
indices = [(i, j) for i in range(3) for j in range(4)]


def pt(K):
    # If N maps h to its 3 by 4 Hankel matrix, return (N K N*)^Gamma.
    return s.Matrix(
        12,
        12,
        lambda i, j: K[indices[j][0] + indices[i][1], indices[i][0] + indices[j][1]],
    )


def zero(x):
    assert s.cancel(x) == 0


def blocks():
    K = s.diag(a, b, 1, 1, b, a)
    for i, c in enumerate([p, q, pc]):
        K[i, i + 3] = c
        K[i + 3, i] = s.conjugate(c)
    S = pt(K)
    sets = [
        [n for n, (i, j) in enumerate(indices) if (j - i) % 3 == t] for t in range(3)
    ]
    for i in range(3):
        for j in range(i):
            assert S[sets[i], sets[j]] == s.zeros(4)
    P, T, Z = [S[sub, sub] for sub in sets]
    assert T == P[::-1, ::-1]
    assert P == s.Matrix([[a, p, b, 1], [pc, 1, q, p], [b, q, 1, 1], [1, pc, 1, b]])
    assert Z == s.Matrix([[1, pc, 1, q], [p, b, q, 1], [1, q, b, p], [q, 1, pc, 1]])
    B = b - 1
    g = pc - q
    M = B - p * pc + q * q
    W = 2 * u - (b + 1) * q
    delta = M + q * W
    for sign in [1, -1]:
        # Reversal eigenspaces with the first two coordinates free.
        E = s.eye(4)[:, :2] + sign * s.eye(4)[::-1, :2]
        H = E.T * Z * E / 2
        assert H[0, 0] == 1 + sign * q
        zero(H.det() - M + sign * W)
        zero(
            M
            - sign * W
            - ((B - 2 * sign * (u - q)) * (1 + sign * q) - g * s.conjugate(g))
        )
    zero(P[1:, 1:].det() - delta)
    zero(delta - (1 + q) * W - (M - W))
    rv = B * W / delta
    dv = 1 + g * W / delta
    ev = 1 + dv + B * M / delta
    for h in P[1:, :] * s.Matrix([1, -rv, -ev, dv]):
        zero(h)
    zero(ev - 1 - dv - rv - B * (M - W) / delta)
    print("Three blocks, parity determinants and both kernel directions verified.")


def compression():
    D = s.Matrix([[1, 0, 0, -r], [0, -e - s.I * z, 0, 0], [0, 0, d + s.I * z, 0]])
    J = D.reshape(12, 1).row_join(D[::-1, ::-1].reshape(12, 1))
    h = s.Matrix([m, l, 1, -1, -l, -m])
    V = s.Matrix(3, 4, lambda i, j: h[i + j])
    assert (s.Matrix([[1, 1 - l, 1]]) * V).applyfunc(s.expand) == s.zeros(1, 4)
    zero(V[:2, 2:].det() + 1 + l)
    Z = J.H * pt(h * h.T) * J
    f, k = Z[0, 0].expand(), Z[0, 1].expand()
    zero(Z[1, 1] - f)
    zero(Z[1, 0] - k)
    zero(f - s.conjugate(f))
    zero(k - s.conjugate(k))
    zero(
        f
        - k
        - z**2 * (l + 1) ** 2
        - (l**2 - 1 - (1 + d) * l - e + r) ** 2
        - (r * m - e + 1 + d) ** 2
    )
    omega = (-1 + s.sqrt(3) * s.I) / 2
    for phase in [omega, -1]:
        v = s.Matrix([phase**i * h[i] for i in range(6)])
        Y = J.H * pt(v * v.H) * J
        if phase == -1:
            expected = s.Matrix([[f, -k], [-k, f]]).subs(r, -r)
        else:
            expected = s.Matrix([[f, k * omega**2], [k * omega, f]])
        for entry in Y - expected:
            zero(entry)
    print("Rank-two recurrence, both modulations and the square identity verified.")
    return f, k


def phase_case(f, k):
    E = 2 + r * (m + y) + s.Rational(2, 3) * (m - 1)
    G = (2 * f - k).subs({e: E, d: 1 + r * y})
    A = 4 * l * l + l * y - 14 * l - 5 * y + 15
    zero(
        G
        - 2 * l * (l + 1) * z**2
        - (
            s.Rational(2, 3) * (l + 1) ** 2 * ((l - 5) * (l - 2) - r * A)
            + 2 * (l + 1) * r * r * (y - 1) * (l * l + l * y - 3)
        )
    )
    zero(4 * (l - 5) * (l - 2) - A - (-14 * l + 25 - (l - 5) * y))
    w = l - 2
    zero(
        (l + 1) * A
        - 3 * l * (1 - 2 * y)
        - (4 * w**3 + (14 + y) * w**2 + 6 * (1 + y) * w + 3 * (1 + y))
    )
    print("Phase-case inequality reduced to its exact factored polynomial.")


def bounds(P):
    shifted = s.Poly(P.subs(l, l + 4), l)
    result = []
    for j in range(shifted.degree() + 1):
        coeff = s.Poly(shifted.nth(j), r, y, z)
        assert all(n % 2 == 0 for i, k, n in coeff.monoms())
        lower = coeff.coeff_monomial(1) - sum(
            abs(t) * s.Rational(1, 4) ** i * s.Rational(1, 2) ** (k + n // 2)
            for (i, k, n), t in coeff.terms()
            if i + k + n
        )
        assert lower > 0
        result.append(lower)
    return result


def cancellation_case(f, k):
    sub = {e: m, d: 1 + y * r}
    f0, k0 = f.subs(sub), k.subs(sub)
    f1, k1 = f.subs(r, -r).subs(sub), k.subs(r, -r).subs(sub)
    assert (
        bounds(-k0)
        == bounds(-k1)
        == [
            s.Rational(11035, 64),
            s.Rational(3181, 16),
            s.Rational(1321, 16),
            s.Rational(117, 8),
            s.Rational(15, 16),
        ]
    )
    delta = bounds((f0 * k1 + f1 * k0) / 2)
    assert len(delta) == 8 and min(delta) == s.Rational(15, 8)
    print(
        "Cancellation case: all shifted coefficients positive, minimum lower bound",
        min(delta),
    )


if __name__ == "__main__":
    blocks()
    f, k = compression()
    phase_case(f, k)
    cancellation_case(f, k)
