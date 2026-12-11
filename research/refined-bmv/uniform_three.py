"""All-degree coefficient certificate for the (n,3) refined BMV bound.

Requires python-flint 0.9.0. The algebra and the two differential ladders
are explained in ThreeLetters.md. All arithmetic uses exact integers.
"""

from flint import fmpz_mpoly_ctx, fmpz_poly


def numerators():
    """Clear the positive denominators with x > y > 1."""
    R = fmpz_mpoly_ctx.get(("x", "y", "u", "v", "n"))
    x, y, u, v, n = R.gens()

    def dx(f):
        return 3*x*f.derivative(0) + n*u*f.derivative(2)

    def dy(f):
        return 3*y*f.derivative(1) + n*v*f.derivative(3)

    C = (n+1)*(n+2)
    p, q, r = x-y, x-1, y-1
    H = 2*(x*x*u**3*r - y*y*v**3*q + p) - C*u*v*p*q*r
    Hb = p*r*(2*dy(H) - 3*n*H) - 6*y*(p-r)*H
    A = p*q*(2*dx(Hb) - 3*n*Hb) - 6*x*(2*q+p)*Hb

    U = 2*(x*x*u**3 - (n+2)*x*y*v**3 + (n+1)*y**2*v**3) - C*u*v**2*p**2
    V = 2*(x*x*u**3 - (n+2)*x + (n+1)) - C*u*q**2
    L = dx(U)*p - 6*x*U
    LL = dx(L)*p - 9*x*L
    T = dx(V)*q - 6*x*V
    S = -2*LL*U*V*q - L*(U*T*p - L*V*q - 3*n*U*V*p*q)
    return -A, A**2 * U**3 * V - S**2 * r**4


def ladder(terms, rates, padding=()):
    """Values at zero after successive (derivative - rate) operations.

    The final zero function is implicit. Multiplication by the rate
    difference deletes the selected exponential and preserves all others.
    """
    for rate in padding:
        yield sum(terms.values())
        terms = {k: v*(rates[k]-rate) for k, v in terms.items() if v}
    for k, rate in rates.items():
        yield sum(terms.values())
        terms = {j: v*(rates[j]-rate) for j, v in terms.items() if j != k and v}
    if terms:
        raise ArithmeticError("incomplete elimination")


def certify(f, start):
    n = fmpz_poly([start, 1])
    powers = [n**k for k in range(int(f.degrees()[-1]) + 1)]
    rows = {}
    t_keys = set()
    for (i, j, h, k, d), c in f.terms():
        # a = exp(s+t), b = exp(t), x=a^3, y=b^3, u=a^n, v=b^n.
        sk, tk = (h, 3*i), (h+k, 3*(i+j))
        t_keys.add(tk)
        row = rows.setdefault(sk, {})
        row[tk] = row.get(tk, 0) + powers[d]*c
    sr = {k: k[0]*n + k[1] for k in sorted(rows)}
    tr = {k: k[0]*n + k[1] for k in sorted(t_keys)}
    print("terms", len(f), "rates", len(sr), len(tr), "start", start, flush=True)

    # For each t-ladder entry at t=0 retain the dependence on s.
    columns = [{} for _ in tr]
    for sk, row in rows.items():
        for j, value in enumerate(ladder(row, tr)):
            if value:
                columns[j][sk] = value

    tested = nonzero = highest = 0
    for j, col in enumerate(columns):
        extra = [-64*n]*280 if j >= 80 else []
        for i, value in enumerate(ladder(col, sr, extra)):
            tested += 1
            if value:
                if any(c < 0 for c in value):
                    raise ArithmeticError(("negative coefficient", j, i))
                nonzero += 1
                highest = max(highest, value.degree())
    print("checked", tested, "nonzero", nonzero, "maximum degree", highest, flush=True)


if __name__ == "__main__":
    for polynomial in numerators():
        certify(polynomial, 1)
