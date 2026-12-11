"""Exact coefficient checks for FiniteMoments.md. Standard library only."""

from fractions import Fraction as Q
from math import comb


def root_series(series):
    """Return rational multipliers of sqrt(series[0]) for the positive root."""
    coeff = [Q(1)]
    for i in range(1, len(series)):
        middle = sum(coeff[j] * coeff[i-j] for j in range(1, i))
        coeff.append((Q(series[i], series[0]) - middle) / 2)
    for i, target in enumerate(series):
        if series[0] * sum(coeff[j] * coeff[i-j] for j in range(i+1)) != target:
            raise ArithmeticError("series square")
    return coeff


def check_height():
    # Expand 1/(1-4t) against the two terms in each numerator.
    left = [sum(4**(i-j) * (9 + 9**j) for j in range(i+1)) for i in range(5)]
    right = [sum(4**(i-j+1) * (9 + 9**(j+1)) for j in range(i+1)) for i in range(4)]
    x, y = root_series(left)[4], root_series(right)[3]
    if (left[0], x, right[0], 6*y) != (10, Q(7507543, 16000), 72, Q(10023, 8)):
        raise ArithmeticError("fourth moment coefficients")
    if not 0 < 10*x*x < 72*y*y:
        raise ArithmeticError("height comparison")
    print("Height at b=4:", x, "*sqrt(10) <", 6*y, "*sqrt(2)")


def check_variations():
    # Dynamic enumeration in the ring of 2x2 matrices over Z[e]/(e^3).
    # A=diag(1,2), B=A+e [[0,1],[1,0]]. Entries saved as row tuples.
    zero = ((0, 0), (0, 0))
    table = {(0, 0): (((1, 0), (0, 1)), zero, zero)}
    tested = 0
    for n in range(13):
        for m in range(13):
            if n + m == 0:
                continue
            a = table.get((n-1, m), (zero,)*3)
            b = table.get((n, m-1), (zero,)*3)
            result = []
            for k in range(3):
                lower = b[k-1] if k else zero
                result.append(tuple((a[k][i][0]+b[k][i][0]+lower[i][1],
                                     2*(a[k][i][1]+b[k][i][1])+lower[i][0])
                                    for i in range(2)))
            table[n, m] = result
            if n and m >= 2:
                got = Q(result[2][0][0]+result[2][1][1], comb(n+m, m))
                want = Q(m*(m-1)*(2**(n+m-1)-1), n+m-1)
                if got != want:
                    raise ArithmeticError((n, m, got, want))
                tested += 1
    print("Word second variations checked:", tested)


if __name__ == "__main__":
    check_height()
    check_variations()
