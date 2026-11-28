"""Independent checks of grid rigidity and the one-deletion construction."""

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
    if len(sys.argv) == 2:
        scan_witnesses(sys.argv[1])
