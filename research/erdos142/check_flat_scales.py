"""Check the progression and grid deficit bounds on every maximizer up to N=16."""

from itertools import product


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


if __name__ == "__main__":
    for k in (3, 4):
        s, p, g = check(k, 16)
        print(f"k={k}: {s} maximizers, {p} progression tests, {g} grid-cell tests")
