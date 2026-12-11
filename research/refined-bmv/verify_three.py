"""Exact coefficient certificates for the three-letter comparison.

Use only Python's standard library. Integer arithmetic in decimal.Decimal
allows fast large products. For the packing proof see ThreeLetters.md.
"""

from decimal import Decimal, Inexact, Rounded, localcontext


def certify(n):
    """Return counts of positive coefficients of -A and D."""
    d = 3 * n
    count = (n + 1) * (n + 2) // 2
    norm = 2 * count * 3**d
    bound = 26 * d**4 * norm**6
    digits = len(str(2 * bound))
    width = 6 * d + 1
    # b = 1 + t, a = 1 + t + u, t = base, u = base**width.
    with localcontext() as ctx:
        ctx.prec = digits * (width**2 + 1)
        ctx.Emax = ctx.prec + 1
        ctx.traps[Inexact] = ctx.traps[Rounded] = True
        b = Decimal(1).scaleb(digits) + 1
        a = Decimal(1).scaleb(digits * width) + b
        # Cube-root spectral coordinates, with the lowest fixed at one.
        ap = [a**(3 * i) for i in range(n + 1)]
        bp = [b**(3 * i) for i in range(n + 1)]

        def moments(powers, v):
            q = count * (a * v**2)**n
            terms = [(n + 1 - i) * ap[i] * powers[n-i] for i in range(n + 1)]
            return tuple(sum((3*i)**j * t for i, t in enumerate(terms)) -
                         n**j * q for j in range(3))

        U, L, LL = moments(bp, b)
        V, T, _ = moments([1] * (n + 1), 1)
        S = -2 * LL * U * V - L * (U*T - L*V - d*U*V)
        # A = (2 a d/da - d)(2 b d/db - d) F(a,b,1).
        A = -n**2 * count * (a*b)**n
        prefix = 0
        for j in range(n + 1):
            prefix += (6*j - d) * bp[j]
            i = n - j
            A += (6*i - d) * ap[i] * prefix
        D = A**2 * U**3 * V - S**2

        def check(number):
            if number < 0 or number != number.to_integral_value():
                raise ValueError("invalid packed coefficient vector")
            raw = format(number, "f")
            raw = raw.zfill(((len(raw) + digits - 1) // digits) * digits)
            if len(raw) > digits * width**2:
                raise ValueError("degree overflow")
            # Since all coefficients have absolute value < base/2, the
            # first negative coefficient would give an oversized digit.
            positive = 0
            for k in range(len(raw) // digits):
                start = len(raw) - (k + 1) * digits
                c = int(raw[start:start+digits])
                i, j = divmod(k, width)
                if c > bound or (c and i + j >= width):
                    raise ValueError((n, i, j, "sign or degree failed"))
                positive += c > 0
            return positive

        return check(-A), check(D)


if __name__ == "__main__":
    for n in range(1, 25):
        print(n, *certify(n), flush=True)
