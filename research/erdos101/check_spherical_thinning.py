"""Exact finite checks for the two-sphere construction and its linear cut."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt


def squared_norm(point):
    return sum(value * value for value in point)


def distance(x, y):
    return sum((u - v) ** 2 for u, v in zip(x, y))


def extrapolate(x, y):
    return tuple(2 * u - v for u, v in zip(x, y))


def coordinate_plane_max(points, dimension):
    maximum = 0
    for fixed in combinations(range(dimension), dimension - 2):
        counts = Counter(tuple(x[i] for i in fixed) for x in points)
        maximum = max(maximum, max(counts.values()))
    return maximum


def shell_test(dimension, alphabet):
    shells = defaultdict(list)
    for point in product(range(alphabet), repeat=dimension):
        shells[squared_norm(point)].append(point)
    radius = max(shells, key=lambda r: (len(shells[r]), -r))
    inner = shells[radius]
    distances = Counter(distance(x, y) for x, y in combinations(inner, 2))
    step = max(distances, key=lambda s: (distances[s], -s))
    edges = []
    outer = set()
    colors = Counter()
    for x, y in combinations(inner, 2):
        if distance(x, y) != step:
            continue
        u, v = extrapolate(x, y), extrapolate(y, x)
        assert len({u, x, y, v}) == 4
        assert squared_norm(u) == squared_norm(v) == radius + 2 * step
        colors[sum(x), sum(y)] += 1
        edges.append((u, x, y, v))
        outer.update((u, v))
    a, b = max(colors, key=lambda key: (colors[key], key))
    kept = {x for x in inner if sum(x) in {a, b}}
    kept.update(v for v in outer if sum(v) in {2 * a - b, 2 * b - a})
    complete = sum(all(p in kept for p in edge) for edge in edges)
    assert complete >= colors[a, b]
    before = coordinate_plane_max(set(inner) | outer, dimension)
    after = coordinate_plane_max(kept, dimension)
    assert after <= 8
    print(f"D={dimension}, m={alphabet}, inner={len(inner)}, four-lines="
          f"{len(edges)}, kept-lines={complete}, coordinate-plane max={before}->{after}")


def circle_points(norm):
    bound = isqrt(norm)
    return [(a, b) for a, b in product(range(-bound, bound + 1), repeat=2)
            if a * a + b * b == norm]


def tilted_test():
    points = [(9 + a, 9 - a, 9 + b, 9 - b) for a, b in circle_points(65)]
    assert len(set(points)) == 16
    assert {sum(x) for x in points} == {36}
    assert {squared_norm(x) for x in points} == {454}
    # Every pair of directions in this 2-plane has coordinate sum zero.
    print("Tilted plane: 16 points on one circle, all with checksum 36.")


def disjoint_circle_test():
    # Half-open first quadrant chooses one representative modulo quarter-turn.
    for j in range(1, 8):
        count = sum(a > 0 and b >= 0 for a, b in circle_points(5 ** j))
        assert count == j + 1
    print("Quadrant counts on squared radii 5^j agree with j+1 for j=1,...,7.")


def stacked_kernel_test():
    # Different measurements on the two coordinate blocks. Enumerate subset
    # sums until two subsets have the same stacked measurements.
    h = 18
    dimension = 2 * h
    center = tuple(100 + (7*i + i*i) % 8 for i in range(dimension))
    matrix = [tuple((3*i + i*i) % 7 - 3 for i in range(dimension)),
              tuple((i*i + 5*i + 1) % 11 - 5 for i in range(dimension))]
    stacked = [row[start:start+h] for row in [*matrix, center] for start in (0, h)]
    zero = (0,) * len(stacked)
    sums = {zero: 0}
    for i in range(h):
        enlarged = dict(sums)
        for value, mask in sums.items():
            color = tuple(a + row[i] for a, row in zip(value, stacked))
            new_mask = mask | (1 << i)
            if color in enlarged:
                old_mask = enlarged[color]
                v = tuple(((new_mask >> j) & 1) - ((old_mask >> j) & 1) for j in range(h))
                break
            enlarged[color] = new_mask
        else:
            sums = enlarged
            continue
        break
    else:
        raise AssertionError("no collision in this example")
    assert any(v)
    assert all(sum(a*b for a, b in zip(row, v)) == 0 for row in stacked)
    points = [tuple([center[i] + a*v[i] for i in range(h)] +
                    [center[h+i] + b*v[i] for i in range(h)])
              for a, b in circle_points(65)]
    assert len(set(points)) == 16
    assert {squared_norm(p) for p in points} == {squared_norm(center) + 65*squared_norm(v)}
    for row in matrix:
        assert {sum(a*b for a, b in zip(row, p)) for p in points} == {
            sum(a*b for a, b in zip(row, center))}
    print("Two dense integer measurements in 36 coordinates share a fibre with a 16-point circle.")


def quadratic_cut_test():
    u = (1, 0, 0, -1, -1, 0, 0, 1)
    w = (0, 1, -1, 0, 0, -1, 1, 0)
    points = [tuple(9 + a*r + b*s for r, s in zip(u, w)) for a, b in circle_points(65)]
    assert len(set(points)) == 16
    assert {squared_norm(p) for p in points} == {8*81 + 4*65}
    levels = {sum(i*x*x for i, x in enumerate(p, 1)) for p in points}
    assert levels == {36*81 + 18*65}
    print("Distinct diagonal weights 1,...,8 are constant on the same 16-point circle as the norm.")


if __name__ == "__main__":
    for parameters in [(3, 9), (4, 7), (4, 10), (5, 5)]:
        shell_test(*parameters)
    tilted_test()
    disjoint_circle_test()
    stacked_kernel_test()
    quadratic_cut_test()
