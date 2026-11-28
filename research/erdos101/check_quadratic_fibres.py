"""Find an exact collision for prescribed quadratic levels and check its circle."""

from collections import defaultdict
from itertools import product
from math import isqrt


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add(x, y, scale=1):
    return tuple(a + scale*b for a, b in zip(x, y, strict=True))


def circle(radius):
    for a in range(-radius, radius + 1):
        rest = radius**2 - a*a
        b = isqrt(rest)
        if b*b == rest:
            yield a, b
            if b:
                yield a, -b


def prescribed_example():
    half = 9
    radius = 65
    zero = (0,) * half
    U = lambda a: (*a, *zero)
    V = lambda a: (*zero, *a)
    p = (1, 2, -1, 3, 2, 1, 1, 2, 1)
    q = (2, 0, 1, -1, 2, 3, 2, 0, 2)
    # The quadratic blocks I+pp^T and I+qq^T do not commute.
    assert dot(p, q) * (p[0]*q[1] - q[0]*p[1]) != 0
    rows = (zero, p, q)
    linear = tuple((*row, *reversed(row)) for row in rows)

    def bilinear(row, x, y):
        return (dot(x, y) + dot(row, x[:half])*dot(row, y[:half]) +
                dot(row, x[half:])*dot(row, y[half:]))

    def levels(x):
        return tuple(bilinear(row, x, x) + dot(ell, x) for row, ell in zip(rows, linear))

    origin = tuple(400 + abs(i % half - 4) % 2 for i in range(2*half))
    groups = defaultdict(list)
    for shift in product((0, 1), repeat=half):
        point = add(origin, U(shift), 2*radius)
        auxiliary = tuple(2*bilinear(row, origin, V(shift)) + dot(ell, V(shift))
                          for row, ell in zip(rows, linear))
        groups[levels(point), auxiliary].append(shift)
    key, group = max(groups.items(), key=lambda item: len(item[1]))
    assert len(group) >= 2
    a, b = group[:2]
    direction = add(a, b, -1)
    center = add(origin, U(add(a, b)), radius)
    orbit = {add(add(center, U(direction), i), V(direction), j) for i, j in circle(radius)}
    assert len(orbit) == 36
    assert add(origin, U(a), 2*radius) in orbit and add(origin, U(b), 2*radius) in orbit
    assert {levels(x) for x in orbit} == {key[0]}
    assert all(0 <= coord < 1024 for point in orbit for coord in point)
    print(f"{2**half} shifts, largest identical tag has {len(group)} shifts.")
    print(f"All {len(orbit)} integer circle points have the prescribed levels {key[0]}.")


def test_missing_polar_condition():
    center = (0, 2)
    left, right, rotated = (-4, 2), (4, 2), (0, 6)
    assert dot(left, left) == dot(right, right) == 20
    assert dot(rotated, rotated) == 36
    assert all(dot(add(point, center, -1), add(point, center, -1)) == 16
               for point in (left, right, rotated))
    print("Dropping the transverse condition changes the level from 20 to 36.")


def short_plane_test():
    directions = list(product((-1, 0, 1), repeat=4))
    weights = [(1, 2, 3, 4), (13, 83, 421, 1627)]
    compatible = [0, 0]
    tested = 0
    for p in directions:
        for q in directions:
            a, b, d = dot(p, p), dot(p, q), dot(q, q)
            if a*d == b*b:
                continue
            tested += 1
            first = tuple(a*x*y - b*x*x for x, y in zip(p, q))
            second = tuple(a*y*y - d*x*x for x, y in zip(p, q))
            assert any(first) or any(second)
            for i, row in enumerate(weights):
                compatible[i] += dot(first, row) == dot(second, row) == 0
    assert compatible[0] > 0 and compatible[1] == 0
    print(f"Among {tested} ordered independent short pairs, the two diagonal forms "
          f"are proportional to the Euclidean metric on {compatible[0]} and {compatible[1]} pairs.")


if __name__ == "__main__":
    prescribed_example()
    test_missing_polar_condition()
    short_plane_test()
