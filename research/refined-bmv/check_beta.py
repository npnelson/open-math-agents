"""Check the beta-product construction and the logarithmic marginal exactly."""
from fractions import Fraction as F
from math import comb, factorial, prod


def verify(n, ell):
    m = n + ell
    a = [F(i, m) for i in range(1, m + 1)]
    b = sorted(F(i, k) for k in (n, ell) for i in range(1, k + 1))
    assert all(0 < x <= y for x, y in zip(a, b, strict=True))
    d_power = F(m**m, n**n * ell**ell)
    moment = F(1)
    for j in range(1, 9):
        # A tie in the parameter lists contributes the constant one.
        moment *= d_power * prod((x+j-1)/(y+j-1) for x, y in zip(a, b, strict=True))
        assert moment == comb(m*j, ell*j)
        integral = F(factorial(n*j-1)*factorial(ell*j-1), factorial(m*j-1))
        assert F(n, m)*moment*integral == F(1, ell*j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(1, 17):
        for ell in range(1, 17):
            verify(n, ell)
    print("256 exponent pairs, 2048 product moments and marginal checks passed")
