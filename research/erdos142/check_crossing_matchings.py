"""Exact disjoint-path witnesses and optional fractional matching experiments."""

from argparse import ArgumentParser
from itertools import product
from random import Random


def letters(state, middle):
    return [(x, z, end) for end, x, z in product(range(2), range(3), range(3))
            if x + z - 2 * middle == 2 + state - 5 * end]


TRANSITIONS = {(e, y): letters(e, y) for e, y in product(range(2), range(3))}


def closed_paths(rank):
    """A fixed 0-to-0 boundary permits concatenating any of the chosen paths."""
    random = Random(142)
    middle_words = []
    for word in product(range(3), repeat=rank):
        count, state = 1, 0
        for y in word:
            opts = TRANSITIONS[state, y]
            count *= len(opts)
            state = opts[0][2]
        if state == 0:
            middle_words.append((word, count))
    random.shuffle(middle_words)
    middle_words.sort(key=lambda pair: pair[1])
    used_x, used_z, selected = {}, {}, {}
    candidates = {}
    for word, _ in middle_words:
        paths = [(0, 0)]
        state = 0
        for i, y in enumerate(word):
            opts = TRANSITIONS[state, y]
            paths = [(a + x * 5**i, b + z * 5**i) for a, b in paths for x, z, _ in opts]
            state = opts[0][2]
        y = sum(digit * 5**i for i, digit in enumerate(word))
        random.shuffle(paths)
        candidates[y] = paths

    def assign(y, x, z):
        if y in selected:
            old_x, old_z = selected[y]
            del used_x[old_x], used_z[old_z]
        used_x[x] = used_z[z] = y
        selected[y] = (x, z)

    def move(y, depth, forbidden_x, forbidden_z, ancestors):
        for x, z in candidates[y]:
            if x in forbidden_x or z in forbidden_z:
                continue
            occupants = {used_x.get(x), used_z.get(z)} - {None, y}
            if not occupants:
                assign(y, x, z)
                return True
            if depth and len(occupants) == 1:
                other = occupants.pop()
                if other not in ancestors and move(other, depth-1, forbidden_x | {x}, forbidden_z | {z}, ancestors | {y}):
                    assign(y, x, z)
                    return True
        return False

    for depth in range(4):
        for y in candidates:
            if y not in selected:
                move(y, depth, set(), set(), set())

    digits = {sum(a*5**i for i, a in enumerate(w)) for w in product(range(3), repeat=rank)}
    target = (5**rank - 1) // 2
    assert set(selected) <= digits and set(used_x) <= digits and set(used_z) <= digits
    assert all(x + z - 2*y == target for y, (x, z) in selected.items())
    assert len({x for x, _ in selected.values()}) == len({z for _, z in selected.values()}) == len(selected)
    return len(selected)


def fractional(max_rank):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    paths = [(e, e, 0, 0, 0) for e in range(2)]
    for r in range(1, max_rank + 1):
        paths = [(a, t, 3*x+i, 3*y+j, 3*z+k) for a, b, x, y, z in paths
                 for j in range(3) for i, k, t in TRANSITIONS[b, j]]
        s = 3**r
        for name, edges in (
            ("free", paths),
            ("cyclic", [p for p in paths if p[0] == p[1]]),
            ("fixed", [p for p in paths if p[0] == p[1] == 0]),
        ):
            vertices = (np.array(edges)[:, 2:] + s * np.arange(3)).flatten()
            incidence = coo_matrix(
                (np.ones(len(vertices)), (np.repeat(np.arange(len(edges)), 3), vertices)),
                shape=(len(edges), 3*s),
            ).tocsr()
            result = linprog(np.ones(3*s), A_ub=-incidence, b_ub=-np.ones(len(edges)), bounds=(0, None))
            if not result.success:
                raise RuntimeError(result.message)
            print(f"rank {r}, {name} boundary, numerical fractional cover {result.fun:.6f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lp", type=int, default=0, help="also solve fractional covers through this rank (SciPy)")
    args = parser.parse_args()
    for rank in range(1, 9):
        print(f"rank {rank}, verified disjoint paths {closed_paths(rank)}")
    if args.lp:
        fractional(args.lp)
