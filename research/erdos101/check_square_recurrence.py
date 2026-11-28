"""Exact tests of the signed-square return and its geometric consequences."""

from itertools import product
from math import isqrt
from random import Random


def find_return(weights, height):
    """Meet in the middle in the two measurements 1 and w."""
    digits = (0, *(sign*k*k for k in range(1, height+1) for sign in (1, -1)))
    mid = len(weights) // 2
    halves = weights[:mid], weights[mid:]
    left = {(0, 0): (0,)*mid}
    for coeffs in product(digits, repeat=mid):
        if any(coeffs):
            key = sum(coeffs), sum(c*w for c, w in zip(coeffs, halves[0]))
            left[key] = coeffs
    for coeffs in product(digits, repeat=len(halves[1])):
        key = -sum(coeffs), -sum(c*w for c, w in zip(coeffs, halves[1]))
        if key in left and (any(left[key]) or any(coeffs)):
            return left[key] + coeffs
    return None


def circle(radius):
    for x in range(-radius, radius + 1):
        rest = radius**2 - x**2
        y = isqrt(rest)
        if y*y == rest:
            yield x, y
            if y:
                yield x, -y


def diagonal_test():
    D = 24
    m = 2**D
    rng = Random(101)
    weights = [rng.randint(1, m) for _ in range(D)]
    frames = []
    for start in (0, D//2):
        block = weights[start:start + D//2]
        for height in (3, 4):
            c = find_return(block, height)
            if c is not None:
                break
            print(f"Block {start+1}-{start+D//2}: no return with heights up to {height}.")
        assert c is not None
        assert sum(c) == sum(k*w for k, w in zip(c, block)) == 0
        u, v = [0]*D, [0]*D
        for j, coeff in enumerate(c, start):
            if coeff > 0:
                u[j] = isqrt(coeff)
            elif coeff < 0:
                v[j] = isqrt(-coeff)
        frames.append((u, v))
        print(f"Block {start+1}-{start+D//2}: signed squares {c}")
    u = [x+y for x, y in zip(frames[0][0], frames[1][0])]
    v = [x+y for x, y in zip(frames[0][1], frames[1][1])]
    radius = 65
    points = {tuple(m//2+p*a+q*b for a, b in zip(u, v)) for p, q in circle(radius)}
    assert len(points) == 36 and all(0 <= x < m for point in points for x in point)
    norm_levels = {sum((x-m//2)**2 for x in point) for point in points}
    weighted_levels = {sum(w*(x-m//2)**2 for w, x in zip(weights, point)) for point in points}
    assert len(norm_levels) == len(weighted_levels) == 1
    print(f"{len(points)} circle points in the positive box. Squared radius {norm_levels.pop()}, "
          f"centered weighted level {weighted_levels.pop()}, largest weight {max(weights)}.")


def modular_test():
    # Opposite endpoints and a zero transverse derivative do not guarantee
    # the whole circle in a target with torsion. The radial tag is essential.
    assert 5 % 5 == (-5) % 5 == 0
    assert (3, 4) in set(circle(5)) and 3 % 5 != 0
    print("Modulo 5 the opposite endpoints have level 0; rotating to (3,4) gives level 3.")


if __name__ == "__main__":
    diagonal_test()
    modular_test()
