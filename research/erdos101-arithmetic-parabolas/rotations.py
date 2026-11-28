"""A finite rotation box on two fixed concentric circles, in rational coordinates."""

from fractions import Fraction
from math import gcd, isqrt


def rotate(u, v):
    x, y, d = u
    a, b, h = v
    real, imag, denom = x*a-y*b, x*b+y*a, d*h
    g = gcd(real, gcd(imag, denom))
    return real//g, imag//g, denom//g


def inverse(u):
    x, y, d = u
    return x, -y, d


def square_root(value):
    p, q = isqrt(value.numerator), isqrt(value.denominator)
    assert p*p == value.numerator and q*q == value.denominator
    return Fraction(p, q)


def rational_offsets():
    a, b = 65**2, 87**2
    base_x, base_y = Fraction(3600), Fraction(94500)
    x, y = base_x, base_y
    for j in range(4):
        slope = (3*x*x-2*(a+b)*x+a*b)/(2*y)
        u = slope*slope+a+b-2*x
        x, y = u, slope*(x-u)-y
        assert y*y == x*(x-a)*(x-b)
        assert x.denominator & -x.denominator == 2**(6+2*j)
        slope = (y-base_y)/(x-base_x)
        z = slope*slope+a+b-base_x-x
        d, inner_y, outer_y = map(square_root, (z, a-z, b-z))
        assert 0 < d < 65 and d*d+inner_y**2 == a and d*d+outer_y**2 == b
        yield d


def main():
    offsets = list(rational_offsets())
    assert len(set(offsets)) == 4
    print(f"four rational offsets verified by doubling; first offset {offsets[0]}")
    # Radius ratio R/r=87/65. Each row is the inner and outer endpoint angle.
    types = [((12, 5, 13), (20, 21, 29)), ((63, 16, 65), (21, 20, 29))]
    length = 8
    directions = {(1, 0, 1)}
    for row in types:
        for rotation in row:
            x, y, d = rotation
            assert x*x+y*y == d*d
            powers = [(1, 0, 1)]
            for _ in range(1, length):
                powers.append(rotate(powers[-1], rotation))
            directions = {rotate(u, v) for u in directions for v in powers}

    total = 0
    for inner, outer in types:
        ix, _, ih = inner
        ox, _, oh = outer
        assert 65*ix*oh == 87*ox*ih
        hits = 0
        for normal in directions:
            endpoints = [rotate(normal, v) for v in (inner, inverse(inner), outer, inverse(outer))]
            if all(v in directions for v in endpoints):
                # The real dot product with the normal equals ix/ih on both rings.
                for v, radius_num, radius_den in zip(endpoints, (1,1,87,87), (1,1,65,65)):
                    dot = v[0]*normal[0] + v[1]*normal[1]
                    assert radius_num*dot*ih == ix*radius_den*v[2]*normal[2]
                hits += 1
        assert 2*hits >= len(directions)
        total += hits
        print(f"offset {ix}/{ih}: {hits} certified lines")
    print(f"{2*len(directions)} circle points; at least {total} distinct four-point lines")


if __name__ == "__main__":
    main()
