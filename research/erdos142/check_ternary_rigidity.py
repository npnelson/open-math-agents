"""Independent checks of grid rigidity and the one-deletion construction."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re
import sys


def grid(axes, radius):
    return {sum(x*h for x, h in zip(v, axes))
            for v in product(range(-radius, radius+1), repeat=len(axes))}


def progressions(points):
    return {(a, d) for a in points for b in points if (d := b-a) > 0
            and a+2*d in points and a+3*d in points}


def centres(points, axes):
    current = points
    for h in axes:
        current = {x for x in current if x+h in current and x-h in current}
    return current


def check_shell(points, axes, inner, outer, origins):
    occupied = set()
    for b in origins:
        extension = {b+x for x in outer}
        assert occupied.isdisjoint(extension)
        assert points & extension == {b+x for x in inner}
        occupied.update(extension)


def exhaust():
    tested = 0
    for rank in range(1, 4):
        for axes in combinations_with_replacement(range(1, 21), rank):
            inner, outer = grid(axes, 1), grid(axes, 2)
            assert (not progressions(inner)) == (len(outer) == 5**rank)
            tested += 1
    paired = 0
    for rank in (1, 2):
        for axes in combinations(range(1, 11), rank):
            inner, outer = grid(axes, 1), grid(axes, 2)
            for b in range(1, 65):
                points = inner | {b+x for x in inner}
                if not progressions(points):
                    check_shell(points, axes, inner, outer, (0, b))
                    paired += 1
    print("direction tuples:", tested, "four-free two-centre families:", paired)


def check_one_hole():
    for rank in range(2, 7):
        low = tuple(5**i for i in range(rank-1))
        length = 2*sum(low)
        axes = (*low, 2*length)
        # Use zero-based digits so the exceptional six points are 0,L,...,5L.
        core = {sum(axes)+x for x in grid(axes, 1)}
        assert len(core) == 3**rank and max(core)+1 == (5**rank+1)//2-2
        assert len(grid(axes, 2)) == 5**rank-4
        assert progressions(core) == {(j*length, length) for j in range(3)}
        assert not progressions(core-{2*length})
    print("one-deletion examples verified for ranks 2 through 6")

def check_punctured_slices():
    n = 10
    cases = eligible = 0
    for mask in range(1 << n):
        points = {i + 1 for i in range(n) if mask & (1 << i)}
        if progressions(points):
            continue
        for axes in ((1,), (2,), (3,), (1, 1), (1, 2), (1, 3)):
            r = len(axes)
            offsets = [sum(h*x for h, x in zip(axes, w))
                       for w in product((-1, 0, 1), repeat=r)]
            costs = {b: sum(b+x not in points for x in offsets)
                     for b in range(n+2)}
            good = [b for b in costs if costs[b] == 0]
            bad = sorted((b for b in costs if costs[b] > 0), key=costs.get)
            candidates = [list(costs), good+bad[:1], good+bad[-2:]]
            for family in candidates:
                holes = sum(costs[b] for b in family)
                occupied = {b+x for b in family for x in offsets} & points
                assert len(occupied)*5**r <= (2*n-1+holes*5**r)*3**r
                if 2*holes <= len(family):
                    assert len(occupied)*5**r <= 2*(2*n-1)*3**r
                    eligible += 1
                cases += 1
    assert eligible > 0
    print("punctured slice families:", cases, "meeting the mean-hole condition:", eligible)


def check_protected_words():
    for d in range(2, 7):
        radix = tuple(5**i for i in range(d))
        low = radix[:-1]
        examples = [(radix, (0, 4*sum(radix)), -sum(radix)),
                    ((*low, 4*sum(low)), (0,), -sum(low))]
        for axes, origins, deleted in examples:
            core = grid(axes, 1)
            points = {b+x for b in origins for x in core} - {deleted}
            assert not progressions(points)
            assert max(sum(b+x not in points for x in core) for b in origins) == 1
            outer = []
            left, right = min(origins), max(origins)
            slack = min(left-min(points), max(points)-right)
            anchor = left if left-min(points) == slack else right
            excluded = 0
            for w in product(range(-2, 3), repeat=d):
                x = sum(h*z for h, z in zip(axes, w))
                down = sum(h*(z//2) for h, z in zip(axes, w))
                up = x-down
                if all(anchor+z in points for z in (down, up, -down, -up)):
                    assert abs(x) <= 2*slack
                else:
                    excluded += 1
                outer.append((x, w.count(0)))
            assert excluded <= 4*2**d
            multiplicities = Counter(b+x for b in origins for x, _ in outer)
            assert max(multiplicities.values()) > 1
            for b in origins:
                for x, zeros in outer:
                    if 4 < 2**max(0, zeros-1):
                        assert multiplicities[b+x] == 1
            for k in range(d+1):
                missed = sum(zeros < k for _, zeros in outer)
                assert missed*2**(d-k) <= 9**d
                if 4 < 2**max(0, k-1) and d > 2:
                    length = max(points)-min(points)+1
                    assert (d-2)*len(origins)*(5**d-missed) <= 2*d*length
    print("protected words checked on within-chart and cross-chart collisions at ranks 2 through 6")

def check_large_boundary():
    # Delete the H lowest ternary words in the proper radix-five grid. The
    # first surviving integer is obtained by reading the base-three digits of H in base five.
    for d in (64, 80, 160, 320):
        holes = 21**d // 20**d
        index = holes
        smallest = 0
        for place in range(d):
            index, digit = divmod(index, 3)
            smallest += digit * 5**place
        length = (5**d+1)//2-smallest
        lower = 10**d-16*(holes+1)*9**d-4*holes*4**d
        assert 0 < lower <= (2*length-1)*2**d
    print("nonvacuous rounded interval bounds verified at ranks 64, 80, 160 and 320")


def read_witnesses(path):
    for line in Path(path).read_text().splitlines():
        match = re.fullmatch(r"a\((\d+)\)=(\d+) from \{([\d, ]+)\}", line.strip())
        if match:
            n, size = map(int, match.group(1, 2))
            points = set(map(int, match[3].split(",")))
            assert len(points) == size and points <= set(range(1, n+1))
            assert not progressions(points)
            yield n, points


def scan_witnesses(path):
    rows = 0
    for n, points in read_witnesses(path):
        rows += 1
        if n not in (30, 60, 90, 120, 142):
            continue
        best = {}
        for rank in (1, 2, 3):
            count, chosen = 0, ()
            for axes in combinations(range(1, (n-1)//2+1), rank):
                if 2*sum(axes) >= n:
                    continue
                starts = centres(points, axes)
                if not starts:
                    continue
                check_shell(points, axes, grid(axes, 1), grid(axes, 2), starts)
                if len(starts) > count:
                    count, chosen = len(starts), axes
            best[rank] = (count, chosen)
        print(n, len(points), best)
    assert rows == 138


if __name__ == "__main__":
    exhaust()
    check_one_hole()
    check_punctured_slices()
    check_protected_words()
    check_large_boundary()
    if len(sys.argv) == 2:
        scan_witnesses(sys.argv[1])
