"""Check the progression and grid deficit bounds on every maximizer up to N=16."""

from itertools import combinations, product


def maximizers(k, n):
    """A bit at position i represents the integer i+1."""
    # Build in increasing order. A new AP must end at the point just added.
    masks = [0]
    for end in range(n):
        forbidden = [
            sum(1 << (end - d * j) for j in range(1, k))
            for d in range(1, end // (k - 1) + 1)
        ]
        masks += [
            mask | (1 << end)
            for mask in masks
            if all(mask & prefix != prefix for prefix in forbidden)
        ]
    best = max(mask.bit_count() for mask in masks)
    return best, [mask for mask in masks if mask.bit_count() == best]


def check(k, limit):
    extrema = [maximizers(k, n) for n in range(limit + 1)]
    progressions = grids = sets = 0
    for n in range(1, limit + 1):
        best, witnesses = extrema[n]
        sets += len(witnesses)
        for m in range(1, n + 1):
            if n % m:
                continue
            q, local_best = n // m, extrema[m][0]
            for d in range(1, q + 1):
                if q % d:
                    continue
                for i in range(d):
                    for u in range(n // d + 1):
                        cell = 0
                        for length in range(n // d - u + 1):
                            if length:
                                cell |= 1 << (i + (u + length - 1) * d)
                            for mask in witnesses:
                                h = (mask & cell).bit_count()
                                assert m*h <= (length + m)*local_best
                                assert length*local_best + m*best <= m*h + (n + 2*m)*local_best
                                progressions += 1
            for side in range(2, q + 1):
                if side*side != q:
                    continue
                for i, j in product(range(side), repeat=2):
                    cell = sum(1 << (i*side*m + j + u*side) for u in range(m))
                    for mask in witnesses:
                        h = (cell & mask).bit_count()
                        assert best + local_best <= h + q*local_best
                        grids += 1
    return sets, progressions, grids


def equal_cells(m):
    """Exact largest achievable minimum load in the four cells of a 2 by 2 grid."""
    n = 4*m
    # Each finite AP is tested as soon as its last occupied cell is assigned.
    cell = lambda x: 2*(x // (2*m)) + x % 2
    edges = [[] for _ in range(4)]
    for d in range(1, (n-1)//3+1):
        for a in range(n-3*d):
            terms = [a+i*d for i in range(4)]
            edges[max(map(cell, terms))].append(sum(1 << x for x in terms))
    pools = [[x for x in range(n) if cell(x) == i] for i in range(4)]
    maximum, _ = maximizers(4, m)
    for target in range(maximum, -1, -1):
        # Deleting surplus elements makes every cell exactly the target size.
        options = [
            [sum(1 << x for x in subset) for subset in combinations(pool, target)]
            for pool in pools
        ]

        def search(i, chosen):
            if i == 4:
                return True
            for part in options[i]:
                joined = chosen | part
                if all(joined & edge != edge for edge in edges[i]) and search(i+1, joined):
                    return True
            return False

        if search(0, 0):
            return maximum, target


if __name__ == "__main__":
    for k in (3, 4):
        s, p, g = check(k, 16)
        print(f"k={k}: {s} maximizers, {p} progression tests, {g} grid-cell tests")
    print("M, r4(M), largest attainable minimum 2 by 2 cell load")
    for m in range(1, 11):
        print(m, *equal_cells(m))
