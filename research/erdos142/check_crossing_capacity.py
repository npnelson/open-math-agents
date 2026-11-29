"""Independent integer checks for the crossing kernels, with an optional SciPy block LP."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product

from check_crossing_matchings import TRANSITIONS


def check_endpoint_order(rank):
    size = 3**rank
    sum_words = []
    for middle in product(range(3), repeat=rank):
        carry = 0
        sums = []
        for digit in middle:
            choices = TRANSITIONS[carry, digit]
            x, z, carry = choices[0]
            assert all(a+b == x+z and t == carry for a, b, t in choices)
            sums.append(x+z)
        sum_words.append(sums)

    # Simultaneously reversing all signs preserves the absolute projection.
    for signs in product((False, True), repeat=rank-1):
        mask = (*signs, False)
        near, far = Counter(), Counter()
        for sums in sum_words:
            transformed = [4-s if flip else s for s, flip in zip(sums, mask)]
            for frequencies, split in ((near, False), (far, True)):
                x = z = 0
                for total in reversed(transformed):
                    digit = max(0, total-2) if split else (total+1)//2
                    x, z = 3*x+digit, 3*z+total-digit
                    split = split or total % 2 == 1
                frequencies.update((x, z, size-1-x, size-1-z))

        near_tail = far_tail = uniform_tail = 0
        for threshold in range(size-1, size//2-1, -1):
            assert near_tail <= uniform_tail <= far_tail
            near_tail += near[threshold]
            far_tail += far[threshold]
            uniform_tail += 4
    print(f"rank {rank}: both bounds verified for every threshold and coordinate sign pattern")


def conditional_middle_lp(max_rank, seconds):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    # Columns index unordered endpoint pairs for each middle word, starting at zero.
    paths = np.zeros((1, 4), dtype=np.int64)
    for rank in range(1, max_rank+1):
        paths = np.concatenate([
            paths[paths[:, 3] == e]*[3, 3, 3, 0] + [x, y, z, t]
            for (e, y), choices in TRANSITIONS.items() for x, z, t in choices
        ])
        x, y, z, _ = paths[paths[:, 0] <= paths[:, 2]].T
        size = 3**rank
        classes = (size+1)//2
        cx = np.minimum(x, size-1-x)
        cz = np.minimum(z, size-1-z)
        columns = np.arange(len(y))
        matrix = coo_matrix(
            (np.ones(3*len(y)), (np.r_[y, size+cx, size+cz], np.tile(columns, 3))),
            shape=(size+classes, len(y)),
        ).tocsr()
        # Each middle word supplies one unit. Each complement class of two
        # endpoint words receives four endpoint occurrences, the singleton two.
        target = np.r_[np.ones(size), np.full(classes-1, 4), 2]
        result = linprog(np.zeros(len(y)), A_eq=matrix, b_eq=target, bounds=(0, None),
                         method="highs", options={"time_limit": seconds})
        print(f"rank {rank}: {len(y):,} columns, {result.message}", flush=True)
        if not result.success:
            break
        assert np.max(np.abs(matrix @ result.x-target)) < 1e-6


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lp", type=int, default=0, help="run the conditional-middle LP through this rank")
    parser.add_argument("--seconds", type=float, default=150, help="solver time limit for each rank")
    args = parser.parse_args()
    for length in range(1, 8):
        check_endpoint_order(length)
    if args.lp:
        conditional_middle_lp(args.lp, args.seconds)
