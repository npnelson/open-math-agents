"""Exact eight-label local obstruction, best-pair bound, and equality classification."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd
from multiprocessing import Pool

from check_pivots import direct_loss
from search import Modulus, direct_valid, return_profile
from seven_pivots import Face, canonical, cross, echelon, implied, line_roots
from six_pivots import solve_row


N = 8
EXTERIOR = range(2, N)
ZERO = (0,) * N
BASIS = tuple(tuple(int(i == j) for i in range(N)) for j in range(1, N))
TORSION = (-4, 4, 0, 0, 0, 0, 0, 0)
HALF_WORDS = tuple(combinations_with_replacement(range(N), 4))


def dot(a, b):
    return (a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3]
            + a[4]*b[4] + a[5]*b[5] + a[6]*b[6] + a[7]*b[7])


def faces():
    for length, reverse in ((2, 2), (2, 3), (3, 2)):
        for removed_size in range(4):
            added_size = length + removed_size - reverse
            if added_size < 0 or removed_size + added_size > 6:
                continue
            for removed in combinations(EXTERIOR, removed_size):
                for added in combinations(sorted(set(EXTERIOR) - set(removed)), added_size):
                    row = (reverse, -length, *(int(i in added) - int(i in removed) for i in EXTERIOR))
                    weight = (6-length-reverse) << (6-removed_size-added_size)
                    yield Face(row, sum(1 << i for i in removed), sum(1 << i for i in added),
                               weight, length == reverse)


FACES = tuple(f for f in faces() if f.removed or f.added)
SINGLETONS = tuple(f.row for f in FACES if f.heavy and f.charge == 32)
HEAVY_TWO = tuple(f for f in FACES if f.heavy and f.charge == 8)
HEAVY_THREE = tuple(f for f in FACES if f.heavy and f.charge == 2)


def coefficients(basis):
    """Inject bounded row evaluations into Z, with room for signed digits."""
    scale = 2 + 48*max((abs(x) for col in basis for x in col), default=0)
    packed = ZERO
    for col in basis:
        packed = tuple(x*scale+y for x, y in zip(packed, col))
    return packed


def impose(state, row):
    offset, modulus, basis = state
    if any(dot(row, col) for col in basis):
        yield from solve_row(offset, modulus, basis, row, dot)
    elif dot(row, offset) % modulus == 0:
        yield state


def impose_all(rows, state=(ZERO, 1, BASIS)):
    if not rows:
        yield state
        return
    for child in impose(state, rows[0]):
        yield from impose_all(rows[1:], child)


def permanent_rival(free, offset, modulus):
    """Count length-four half words whose pair has the all-ones total."""
    stride = 16*modulus
    labels = [x*stride+y for x, y in zip(free, offset)]
    def reduce_sum(raw):
        low = raw % stride
        return raw-low + low % modulus
    sums = Counter(reduce_sum(labels[i]+labels[j]+labels[k]+labels[l])
                   for i, j, k, l in HALF_WORDS)
    total = reduce_sum(sum(labels))
    count = 0
    for key, multiplicity in sums.items():
        high = total - total % stride - key + key % stride
        partner = high + (total % stride - key % stride) % modulus
        count += multiplicity*sums[partner]
    # The all-ones word gives exactly C(8,4) ordered pairs of half words.
    assert count >= 70
    return count > 70


def local_seeds(threshold):
    """Use the maximum 24 covered masks and at most two full-support swaps."""
    first = HEAVY_TWO[0]
    symmetries = []
    for perm in permutations(EXTERIOR):
        for sign, ends in ((1, (0, 1)), (-1, (1, 0))):
            order = ends + perm
            if tuple(sign*first.row[i] for i in order) == first.row:
                symmetries.append((order, sign))
    seen = set()
    if threshold not in (32, 33):
        raise ValueError("the local seed reduction covers thresholds 32 and 33")
    for second in HEAVY_TWO:
        if not cross(first, second):
            continue
        if threshold <= 32:
            key = min(tuple(sign*second.row[i] for i in order) for order, sign in symmetries)
            if key not in seen:
                seen.add(key)
                yield first.row, key
            continue
        for third in (*HEAVY_TWO, *HEAVY_THREE):
            if not cross(first, third) or not cross(second, third):
                continue
            key = min(tuple(sorted(tuple(sign*f.row[i] for i in order) for f in (second, third)))
                      for order, sign in symmetries)
            if key not in seen:
                seen.add(key)
                yield first.row, *key


def local_search(threshold=33):
    stats = Counter()
    found = []
    def visit(state, candidates):
        offset, modulus, basis = state
        free = coefficients(basis)
        def fixed(row):
            return dot(row, free) == 0 and dot(row, offset) % modulus == 0
        stats["components"] += 1
        if fixed(TORSION) or any(fixed(row) for row in SINGLETONS):
            stats["excluded pair"] += 1
            return
        if permanent_rival(free, offset, modulus):
            stats["rival"] += 1
            return
        true = [f for f in FACES if fixed(f.row)]
        score = sum(f.charge for f in true)
        if score >= threshold:
            stats["surviving component"] += 1
            found.append((state, score))
            return
        moving = [f for f in candidates
                  if dot(f.row, free) and all(cross(f, g) for g in true)]
        available = sum(f.charge for f in moving)
        for i, face in enumerate(moving):
            if score + available < threshold:
                break
            for child in impose(state, face.row):
                visit(child, moving[i+1:])
            available -= face.charge

    allowed = sorted((f for f in FACES if f.row not in SINGLETONS), key=lambda f: -f.charge)
    for rows in local_seeds(threshold):
        stats["seeds"] += 1
        for state in impose_all(rows):
            visit(state, allowed)
    return stats, found


PAIRS = tuple(combinations(range(N), 2))


def equation(*terms):
    row = [0]*N
    for index, coefficient in terms:
        row[index] += coefficient
    return tuple(row)


SWAP_OPTIONS = {}
for a, b in PAIRS:
    outside = set(range(N)) - {a, b}
    SWAP_OPTIONS[a, b] = (equation((a, -4), (b, 4)),
                          *(equation((a, 2), (b, -2), (x, -1), (y, 1))
                            for x, y in permutations(sorted(outside), 2)))
TRIPLES = tuple(equation((a, 2), (b, -3), (c, 1)) for a, b, c in permutations(range(N), 3))
FIRST_SWAP = equation((0, 2), (1, -2), (2, -1), (3, 1))
NEXT_SWAP = {
    "plus": equation((0, 3), (1, -4), (4, 1)),
    "minus": equation((0, -5), (1, 4), (4, 1)),
    "two new": equation((0, 4), (1, -4), (4, -1), (5, 1)),
}


def pending_equations(constraints, free, offset, modulus):
    """Unmet disjunctions, deduplicated up to sign; None means an impossible pair."""
    pending = []
    for alternatives in constraints:
        moving = {}
        for row in alternatives:
            slope = dot(row, free)
            if slope == 0:
                if not dot(row, offset) % modulus:
                    break
                continue
            rhs = -dot(row, offset) % modulus
            if slope < 0:
                slope, rhs = -slope, -rhs % modulus
            moving[slope, rhs] = row
        else:
            if not moving:
                return None
            pending.append(moving)
    return pending


def global_search(seed):
    """Try to realize a singleton exchange at every admissible pair."""
    nodes = Counter()
    found = set()
    def visit(state):
        offset, modulus, basis = state
        free = coefficients(basis)
        nodes[len(basis)] += 1
        if permanent_rival(free, offset, modulus):
            return
        if any(not dot(r, free) and not dot(r, offset) % modulus for r in TRIPLES):
            return
        pending = pending_equations(SWAP_OPTIONS.values(), free, offset, modulus)
        if pending is None:
            return
        if not pending:
            # At opposite extrema of a nonconstant free coordinate the
            # doubled difference exceeds the span of all label differences.
            assert not basis
            found.add((modulus, tuple(sorted(offset))))
            return
        for row in min(pending, key=len).values():
            for child in impose(state, row):
                visit(child)

    for state in impose_all((FIRST_SWAP, NEXT_SWAP[seed])):
        visit(state)
    return nodes, found


def path_roots():
    """Continue 0,g,3g until a label repeats or the successor is inadmissible."""
    for order in range(2, 257):
        path = [0, 1, 3 % order]
        if len(set(path)) != 3:
            continue
        while len(path) <= N and 4*(path[-1]-path[-2]) % order:
            successor = (3*path[-1]-2*path[-2]) % order
            if successor in path:
                break
            path.append(successor)
        if len(path) > N or not direct_valid(tuple(sorted(path)), order):
            continue
        if any(not (3*(a-b)) % order for a, b in combinations(path, 2)):
            continue
        size = len(path)
        yield tuple(path + [0]*(N-size)), order, BASIS[size-1:]


def difference_rows(a, b, k, edges):
    return [equation((a, k), (b, -k), (x, -1), (y, 1)) for x, y in edges]


def tight_constraints(antipodes):
    constraints = []
    for a, b in PAIRS:
        potential = SWAP_OPTIONS[a, b] + tuple(equation((a, 2), (b, -3), (c, 1))
                                                   for c in range(N) if c not in (a, b))
        potential += tuple(equation((a, 3), (b, -2), (c, -1)) for c in range(N) if c not in (a, b))
        if antipodes is None or a in antipodes or b in antipodes:
            constraints.append(potential)
            continue
        outside = set(range(N)) - {a, b}
        edges = [(x, y) for x, y in permutations(sorted(outside), 2) if x in antipodes or y in antipodes]
        for k in (4, 6, 8):
            constraints.append(potential + tuple(difference_rows(a, b, k, edges)))
    return constraints


def tight_search(state, antipodes=None):
    constraints = tight_constraints(antipodes)
    found = set()
    nodes = Counter()
    def point(offset, modulus):
        labels = tuple(sorted(x % modulus for x in offset))
        if len(set(labels)) != N or modulus < 128 or not direct_valid(labels, modulus):
            return
        if all(direct_loss(labels, modulus, a, b) >= 32 for a, b in combinations(labels, 2)
               if 4*(a-b) % modulus):
            found.add((modulus, labels))

    def visit(state):
        offset, modulus, basis = state
        nodes[len(basis)] += 1
        free = coefficients(basis)
        if any(free[a] == free[b] and not (3*(offset[a]-offset[b])) % modulus for a, b in PAIRS):
            return
        if permanent_rival(free, offset, modulus):
            return
        pending = pending_equations(constraints, free, offset, modulus)
        if pending is None:
            return
        if not basis:
            point(offset, modulus)
            return
        assert pending
        if len(basis) == 1:
            for x, den in line_roots(pending, modulus):
                nodes[0] += 1
                d = gcd(den, modulus)
                common = modulus*(den//d)
                labels = tuple((a*(den//d)+b*x*(modulus//d)) % common for a,b in zip(offset,basis[0]))
                reduce_by = gcd(common, *labels)
                point(tuple(t//reduce_by for t in labels), common//reduce_by)
            return
        for row in min(pending, key=len).values():
            for child in impose(state, row):
                visit(child)

    visit(state)
    return nodes, found


def exceptional_roots(components):
    for (offset, modulus, basis), score in components:
        free = coefficients(basis)
        def fixed(row):
            return not dot(row, free) and not dot(row, offset) % modulus
        true = [f for f in FACES if fixed(f.row)]
        assert score == 32 and len(true) == 4 and all(f in HEAVY_TWO for f in true)
        poles = [(a, b) for a, b in PAIRS if free[a] == free[b]
                 and (offset[a]-offset[b]) % modulus != 0 and 2*(offset[a]-offset[b]) % modulus == 0]
        assert len(poles) == 1 and all(x in EXTERIOR for x in poles[0])
        if any(free[a] == free[b] and 3*(offset[a]-offset[b]) % modulus == 0 for a, b in PAIRS):
            continue
        edges = [(x, y) for x, y in permutations(EXTERIOR, 2) if x in poles[0] or y in poles[0]]
        for k in (4, 6, 8):
            assert any(fixed(row) for row in difference_rows(0, 1, k, edges))
        yield (offset, modulus, basis), poles[0]


def crossed_leaves(rows):
    lookup = {f.row: f for f in FACES}
    forced = [lookup[row] for row in rows]
    possible = sorted((f for f in FACES if f.row not in SINGLETONS and all(cross(f, g) for g in forced)),
                      key=lambda f: -f.charge)
    def visit(chosen, score, options):
        if score > 32:
            yield chosen
            return
        available = sum(f.charge for f in options)
        for i, face in enumerate(options):
            if score + available <= 32:
                break
            rest = [g for g in options[i+1:] if cross(g, face)]
            yield from visit((*chosen, face.row), score + face.charge, rest)
            available -= face.charge
    yield from visit(rows, sum(f.charge for f in forced), possible)


def rival_rows():
    rows = (tuple(word.count(i)-1 for i in range(N)) for word in combinations_with_replacement(range(N), N))
    return sorted((r for r in rows if any(r)), key=lambda r: sum(x*x for x in r))


def integer_local():
    stats = Counter()
    rivals = rival_rows()
    doubled_edges = [equation((x, 2), (y, -2)) for x, y in PAIRS]
    for seed in local_seeds(33):
        for rows in crossed_leaves(seed):
            base = echelon(rows)
            if implied(base, TORSION):
                stats["inadmissible"] += 1
            elif any(implied(base, r) for r in SINGLETONS):
                stats["singleton"] += 1
            elif any(implied(base, r) for r in rivals):
                stats["rival"] += 1
            else:
                assert sum(implied(base, r) for r in doubled_edges) >= 2
                stats["multiple antipodes"] += 1
    return stats


def integer_global(seed):
    rivals = rival_rows()
    stats = Counter()
    def visit(rows):
        pivots = echelon(rows)
        if any(implied(pivots, r) for r in rivals):
            stats["rival"] += 1
            return
        if any(implied(pivots, r) for r in TRIPLES):
            stats["triple"] += 1
            return
        for options in SWAP_OPTIONS.values():
            if not any(implied(pivots, r) for r in options):
                stats["split"] += 1
                for row in options:
                    visit((*rows, row))
                return
        raise AssertionError(("unresolved all-pairs branch", rows))
    visit((FIRST_SWAP, NEXT_SWAP[seed]))
    return stats


BINARY = tuple(2**i - 1 for i in range(8))
SHARP = {(m, BINARY) for m in (248, 252, 254, 255, 256)} | {
    (254, (0, 1, 64, 96, 112, 120, 124, 126))}


def direct_scores(labels, modulus):
    scores = {}
    assert direct_valid(labels, modulus)
    assert not permanent_rival(ZERO, labels, modulus)
    for a, b in combinations(labels, 2):
        if not 4*(b-a) % modulus:
            continue
        ordered = (a, b, *(x for x in labels if x not in (a, b)))
        projected = sum(f.charge for f in FACES if not dot(f.row, ordered) % modulus)
        profile = return_profile(labels, modulus, a, b)
        actual = sum(max(0, 6-l-h)*count for (l, h), count in profile.items())
        assert actual == projected == direct_loss(labels, modulus, b, a)
        scores[a, b] = actual
    return scores


def replay_modulus(modulus):
    counts = Counter()
    tight = set()
    for labels in Modulus(modulus).orbits(N):
        if gcd(modulus, *labels) != 1:
            continue
        best = min(direct_scores(labels, modulus).values())
        assert best <= 32
        counts[best] += 1
        if best == 32:
            tight.add((modulus, canonical(modulus, labels)))
    return counts, tight


def controls():
    for m, labels in SHARP:
        assert canonical(m, labels) == labels and min(direct_scores(labels, m).values()) == 32
    invalid = tuple(range(N))
    assert permanent_rival(ZERO, invalid, 251) and not direct_valid(invalid, 251)
    stress = (0, 1, 49, 69, 73, 81, 241, 247)
    scores = direct_scores(stress, 336)
    true = [f for f in FACES if not dot(f.row, stress) % 336]
    assert len(true) == 4 and all(f in HEAVY_TWO for f in true)
    assert scores[0, 1] == 32 and scores[49, 81] == 0
    # A new bit in a coset of order nine is independent of every short return.
    for m, parent in ((127, BINARY[:-1]), (192, (0, 16, 29, 54, 80, 156, 188))):
        lift = tuple(sorted((1, *(9*x for x in parent))))
        lifted = direct_scores(lift, 9*m)
        for a, b in combinations(parent, 2):
            if 4*(b-a) % m:
                assert lifted[9*a, 9*b] == 2*direct_loss(parent, m, a, b)


def classify(workers):
    stats, components = local_search(32)
    regular = [(state, None) for state in path_roots()]
    exceptional = list(exceptional_roots(components))
    print("Equality seeds:", stats, "path orders", [state[1] for state, _ in regular],
          "exceptional components after the order-three check", len(exceptional), flush=True)
    with Pool(workers) as pool:
        results = pool.starmap(tight_search, [*regular, *exceptional], chunksize=1)
    for case, group in (("path", results[:len(regular)]), ("exceptional", results[len(regular):])):
        nodes = Counter()
        orbits = set()
        for visits, points in group:
            nodes.update(visits)
            orbits.update((m, canonical(m, labels)) for m, labels in points)
        print(case, "nodes", sorted(nodes.items()), "sharp orbits", sorted(orbits), flush=True)
        assert orbits == (SHARP if case == "path" else set())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tight", action="store_true", help="classify the equality cases for every modulus")
    parser.add_argument("--replay", type=int, nargs="+", help="independently enumerate all primitive valid sets at these moduli")
    parser.add_argument("--workers", type=int, choices=range(1, 13), default=4)
    args = parser.parse_args()
    controls()
    stats, hits = local_search()
    assert not hits
    print("Local components:", stats, "integer leaves:", integer_local(), flush=True)
    for name in NEXT_SWAP:
        visits, hits = global_search(name)
        assert not hits
        print(name, "components", sorted(visits.items()), "integer tree", integer_global(name), flush=True)
    if args.tight:
        classify(args.workers)
    if args.replay:
        if min(args.replay) < 1:
            parser.error("use positive moduli")
        with Pool(args.workers) as pool:
            for m, (counts, tight) in zip(args.replay, pool.map(replay_modulus, args.replay)):
                assert tight == {(n, a) for n, a in SHARP if n == m}
                print(m, "primitive orbits by minimum numerator", sorted(counts.items()), flush=True)
