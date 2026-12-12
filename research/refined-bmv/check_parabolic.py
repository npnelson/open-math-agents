"""Exact scalar checks for Parabolic.md and Averaging.md (standard library)."""

from fractions import Fraction as F
from itertools import product
from math import comb


def check_projective(u, v, s):
    ell = u+v+2*s
    x, y = (u-v)/ell, 1-4*s/ell
    assert y-x*x == 4*(u*v-s*s)/ell**2
    xu, xv = (2*v+2*s)/ell**2, -(2*u+2*s)/ell**2
    yu = yv = 4*s/ell**2
    assert xu*yv-xv*yu == 8*s/ell**3


def check_loss(n, m):
    total = n+m
    actual = F(n*n*m*m, 24) - F(comb(n, 2)*comb(m, 2), 6)
    assert actual == F(n*m*(total-1), 24)
    # Integral of s^(N-2) (1-s)^2 over [0,1].
    beta = F(1, total-1) - F(2, total) + F(1, total+1)
    lost = F(4, 3)/(64*beta)
    assert lost == F((total-1)*total*(total+1), 96) > actual


if __name__ == "__main__":
    nodes = [F(i, 7) for i in range(1, 18)]
    for point in product(nodes, repeat=3):
        check_projective(*point)
    pairs = [(n, m) for n, m in product(range(1, 61), repeat=2)
             if abs(n-m) < 4 and n+m > 2]
    for n, m in pairs:
        check_loss(n, m)
    print(len(nodes)**3, "projective identities,", len(pairs), "coefficient comparisons")
