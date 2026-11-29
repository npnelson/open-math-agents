"""Exact seven-label short-return calculations in Q/Z."""

from collections import Counter
import argparse
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd
from multiprocessing import Pool
from typing import NamedTuple

from check_pivots import direct_loss
from search import Modulus, direct_valid, return_profile
from six_pivots import has_triple, solve_row


N = 7
PAIRS = tuple(combinations(range(N), 2))
ZERO = (0,)*N
BASIS = tuple(tuple(int(i == j) for i in range(N)) for j in range(1, N))


def dot(a, b):
    return (a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3]
            + a[4]*b[4] + a[5]*b[5] + a[6]*b[6])


class Face(NamedTuple):
    row: tuple
    removed: int
    added: int
    charge: int
    heavy: bool


def short_faces(a, b):
    exterior = set(range(N)) - {a, b}
    for length, other in [(2, 2), (2, 3), (3, 2)]:
        for size in range(1, 5):
            added = length + size - other
            if added < 1 or added + size > 5:
                continue
            for old in combinations(sorted(exterior), size):
                for new in combinations(sorted(exterior - set(old)), added):
                    row = [0]*N
                    row[a], row[b] = other, -length
                    for i in old:
                        row[i] = -1
                    for i in new:
                        row[i] = 1
                    yield Face(tuple(row), sum(1 << i for i in old), sum(1 << i for i in new),
                               (6-length-other) << (5-size-added), length == other)


FACES = {p: tuple(short_faces(*p)) for p in PAIRS}
TORSION = {(a, b): tuple(4*((i == b)-(i == a)) for i in range(N)) for a, b in PAIRS}
ORDER_THREE = tuple(tuple(3*((i == b)-(i == a)) for i in range(N)) for a,b in PAIRS)
RIVALS = tuple(tuple(word.count(i)-1 for i in range(N))
               for word in combinations_with_replacement(range(N), N) if len(set(word)) < N)
TRIPLES = tuple(tuple(2*(i == a)-3*(i == b)+(i == c) for i in range(N))
                for a, b, c in permutations(range(N), 3))
FORBIDDEN = TRIPLES + RIVALS
SWAPS = {p: (TORSION[p], *(f.row for f in fs if f.heavy and f.charge == 16))
         for p, fs in FACES.items()}


def one_bit_faces(a, b):
    for z in set(range(N)) - {a,b}:
        yield Face(tuple(2*(i == a)-3*(i == b)+(i == z) for i in range(N)), 0, 1 << z, 16, False)
        yield Face(tuple(3*(i == a)-2*(i == b)-(i == z) for i in range(N)), 1 << z, 0, 16, False)


ALL_FACES = {p: FACES[p] + tuple(one_bit_faces(*p)) for p in PAIRS}
BASIC = {p: SWAPS[p] + tuple(f.row for f in one_bit_faces(*p)) for p in PAIRS}


def cross(f, h):
    return (f.removed & h.added) and (h.removed & f.added)


def local_families(threshold, *, light_starts=False):
    """Sufficient crossed families, named by their largest-priority face type."""
    faces = FACES[0, 1]
    def extend(chosen, candidates, score):
        if score >= threshold:
            yield tuple(chosen)
            return
        available = sum(f.charge for f in candidates)
        for i, f in enumerate(candidates):
            if score + available < threshold:
                break
            rest = [g for g in candidates[i+1:] if cross(f, g)]
            yield from extend([*chosen, f], rest, score+f.charge)
            available -= f.charge

    kinds = [(2,2), (2,1), (3,2)] if light_starts else [(1,1), (2,2)]
    for old_size, new_size in kinds:
        old = sum(1 << i for i in range(2, 2+old_size))
        new = sum(1 << i for i in range(2+old_size, 2+old_size+new_size))
        first = next(f for f in faces if f.removed == old and f.added == new)
        others = [f for f in faces if cross(first, f) and f.charge < 16
                  and (first.heavy or (not f.heavy and f.charge <= first.charge))]
        others.sort(key=lambda f: -f.charge)
        yield from extend([first], others, first.charge)


def projection(basis):
    # A signed difference of two short rows has l1 norm at most 20.
    # This radix keeps distinct coefficient vectors distinct up to sign.
    scale = 2 + 24*max(abs(x) for col in basis for x in col)
    free = ZERO
    for col in basis:
        free = tuple(x*scale+y for x, y in zip(free, col))
    return free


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


def echelon(rows):
    """Integer row reduction using unimodular operations, retaining divisibility."""
    matrix = list(rows)
    if not matrix:
        return []
    pivots = []
    rank = 0
    for j in range(len(matrix[0])):
        nonzero = next((i for i in range(rank, len(matrix)) if matrix[i][j]), None)
        if nonzero is None:
            continue
        matrix[rank], matrix[nonzero] = matrix[nonzero], matrix[rank]
        for i in range(rank+1, len(matrix)):
            while matrix[i][j]:
                q = matrix[rank][j] // matrix[i][j]
                matrix[rank], matrix[i] = matrix[i], tuple(a-q*b for a,b in zip(matrix[rank],matrix[i]))
        if matrix[rank][j] < 0:
            matrix[rank] = tuple(-a for a in matrix[rank])
        pivots.append((j, matrix[rank]))
        rank += 1
    return pivots


def implied(pivots, row):
    for j, base in pivots:
        q, rem = divmod(row[j], base[j])
        if rem:
            return False
        if q:
            row = tuple(a-q*b for a,b in zip(row,base))
    return not any(row)


def local_check():
    counts = Counter()
    for family in local_families(17):
        counts[family[0].charge] += 1
        if family[0].charge == 16:
            continue
        rows = [f.row for f in family]
        pivots = echelon(rows)
        assert any(implied(pivots, r) for r in (*RIVALS, TORSION[0, 1]))
        for offset, m, basis in impose_all(rows):
            free = projection(basis) if basis else ZERO
            assert any(dot(row, free) == 0 and dot(row, offset) % m == 0
                       for row in (*RIVALS, TORSION[0, 1]))
    assert counts == {4: 143, 16: 18}
    return counts


def seed(kind):
    # x0=0, x1=g, x3=x2+2g. The next edge realizes 4g.
    if kind == "two new":
        # (0,g,x,x+2g,z,z+4g,t), with coordinates (g,x,z,t).
        return [(0, 1, 0, 2, 0, 4, 0), (0, 0, 1, 1, 0, 0, 0),
                (0, 0, 0, 0, 1, 1, 0), BASIS[5]]
    # (0,g,x,x+2g,±4g,z,t), using reflection about g/2 when needed.
    k = {"plus": 4, "minus": -4}[kind]
    return [(0, 1, 0, 2, k, 0, 0), (0, 0, 1, 1, 0, 0, 0), BASIS[4], BASIS[5]]


@lru_cache(maxsize=2048)
def geometry(basis, basic=False):
    free = projection(basis)
    forbidden = (*RIVALS,*ORDER_THREE) if basic else FORBIDDEN
    invalid = [row for row in forbidden if dot(row, free) == 0]
    constraints = []
    for rows in (BASIC if basic else SWAPS).values():
        fixed, moving = [], []
        for row in rows:
            slope = dot(row, free)
            if slope == 0:
                fixed.append(row)
            else:
                moving.append((row, slope))
        constraints.append((fixed, moving))
    return invalid, constraints


def choices(offset, m, constraints):
    """For each unsatisfied pair keep distinct nonconstant equations up to sign."""
    pending = []
    for fixed, moving in constraints:
        if any(dot(row, offset) % m == 0 for row in fixed):
            continue
        distinct = {}
        for row, slope in moving:
            rhs = (-dot(row, offset) if slope > 0 else dot(row, offset)) % m
            distinct[abs(slope), rhs] = row
        pending.append(distinct)
    # Opposite extremes in a nonconstant free coordinate cannot have a
    # permanent four-torsion equality or a permanent exterior singleton swap.
    assert pending
    return pending


def line_roots(pending, m):
    """Keep a superset of the solutions, then test all constraints at each point."""
    remaining = None
    for equations in sorted(pending, key=lambda eq: sum(s for s, _ in eq)):
        roots = set()
        for slope, rhs in equations:
            den = m*slope
            for x in range(rhs, den, m):
                divisor = gcd(x, den)
                roots.add((x//divisor, den//divisor))
        remaining = roots if remaining is None else remaining & roots
        if len(remaining) <= 6:
            break
    return remaining


def all_swaps(labels, m):
    values = set(labels)
    for a, b in combinations(labels, 2):
        step = (b-a) % m
        if 4*step % m:
            outside = values - {a, b}
            if not any((x + 2*step) % m in outside for x in outside):
                return False
    return True


def search_closure(state, basic):
    nodes = Counter()
    found = set()
    def visit(offset, m, basis):
        nodes[len(basis)] += 1
        invalid, constraints = geometry(tuple(basis),basic)
        if any(dot(row, offset) % m == 0 for row in invalid):
            return
        pending = choices(offset, m, constraints)
        if len(basis) > 1:
            for row in min(pending, key=len).values():
                for state in impose((offset, m, basis), row):
                    visit(*state)
            return
        for x, den in line_roots(pending, m):
            nodes[0] += 1
            common = gcd(m, den)
            modulus = m * (den//common)
            if modulus < 64:
                continue
            point = tuple((v*(den//common) + b*x*(m//common)) % modulus
                          for v, b in zip(offset, basis[0]))
            divisor = gcd(modulus, *point)
            modulus //= divisor
            labels = tuple(sorted(v//divisor for v in point))
            if modulus < 64 or len(set(labels)) < N:
                continue
            if basic:
                if any(all(dot(r, labels) % modulus for r in rs) for rs in BASIC.values()):
                    continue
            elif not all_swaps(labels, modulus):
                continue
            if direct_valid(labels, modulus):
                found.add((modulus, labels))
    visit(*state)
    return nodes, found


def search_seed(kind):
    nodes, found = search_closure((ZERO, 1, seed(kind)),False)
    return kind, nodes, found


SEED_EQUATIONS = {
    "plus": (3, -4, 0, 0, 1, 0, 0),
    "minus": (-5, 4, 0, 0, 1, 0, 0),
    "two new": (4, -4, 0, 0, -1, 1, 0),
}


def integer_proof(kind):
    """Verify the singleton obstruction using only integral linear combinations."""
    stats = Counter()
    def visit(rows):
        pivots = echelon(rows)
        if any(implied(pivots, r) for r in RIVALS):
            stats["rival"] += 1
            return
        if any(implied(pivots, r) for r in TRIPLES):
            stats["triple"] += 1
            return
        for pair, alternatives in SWAPS.items():
            if any(implied(pivots, r) for r in alternatives):
                continue
            stats["split"] += 1
            for r in alternatives:
                visit((*rows, r))
            return
        raise AssertionError(("unresolved singleton relations", rows))
    visit(((2,-2,-1,1,0,0,0), SEED_EQUATIONS[kind]))
    return stats


@lru_cache(maxsize=None)
def stabilizer(first):
    changes = []
    for outside in permutations(range(2, N)):
        for start, sign in [((0, 1), 1), ((1, 0), -1)]:
            perm = start + outside
            if tuple(sign*first[i] for i in perm) == first:
                changes.append((perm, sign))
    return changes


def no_swap_roots(threshold, allow_triples=False):
    """Use the established existence of an admissible pair without a singleton swap."""
    seen = set()
    forbidden = ((*RIVALS, *ORDER_THREE, *BASIC[0,1]) if allow_triples
                 else (*FORBIDDEN, *SWAPS[0, 1]))
    for family in local_families(threshold, light_starts=True):
        rows = tuple(f.row for f in family)
        key = min(tuple(sorted(tuple(sign*r[i] for i in perm) for r in rows))
                  for perm, sign in stabilizer(rows[0]))
        if key in seen:
            continue
        seen.add(key)
        for offset, m, basis in impose_all(rows):
            free = projection(basis) if basis else ZERO
            if not any(dot(r, free) == 0 and dot(r, offset) % m == 0 for r in forbidden):
                yield offset, m, tuple(basis)


@lru_cache(maxsize=1024)
def score_geometry(basis, allow_triples):
    free = projection(basis)
    forbidden = (*RIVALS, *ORDER_THREE) if allow_triples else FORBIDDEN
    invalid = [r for r in forbidden if not dot(r, free)]
    data = []
    for pair, faces in (ALL_FACES if allow_triples else FACES).items():
        fixed, moving = [], []
        for f in faces:
            slope = dot(f.row, free)
            if slope:
                moving.append((f, slope))
            else:
                fixed.append(f)
        t = TORSION[pair]
        data.append((t, dot(t, free), fixed, moving))
    return invalid, data


def score_choices(offset, m, data, threshold):
    """Return necessary branching equations and exact line weights for deficient pairs."""
    pending = []
    for torsion, slope_t, fixed, moving in data:
        if not slope_t and not dot(torsion, offset) % m:
            continue
        true = [f for f in fixed if not dot(f.row, offset) % m]
        score = sum(f.charge for f in true)
        if score >= threshold:
            continue
        need = threshold - score
        possible = [(f, slope) for f, slope in moving if all(cross(f, g) for g in true)]
        # An outside mask with all five bits fixed contributes one. For each
        # orientation the doubled subset sum has at most two preimages.
        heavy_needed = threshold > 12 and not any(f.heavy or f.charge == 16 for f in true)
        fixed_full = sum(f.charge for f in true if f.charge == 1)
        can_omit_full = need > 4-fixed_full
        options = {}
        weighted = {}
        for f, slope in possible:
            rhs = (-dot(f.row, offset) if slope > 0 else dot(f.row, offset)) % m
            key = abs(slope), rhs
            weighted[key] = weighted.get(key, 0) + f.charge
            if (not heavy_needed or f.heavy or f.charge == 16) and (not can_omit_full or f.charge > 1):
                options[key] = f.row
        if slope_t:
            rhs = (-dot(torsion, offset) if slope_t > 0 else dot(torsion, offset)) % m
            key = abs(slope_t), rhs
            options[key] = torsion
            weighted[key] = need
        pending.append((options, weighted, need))
    return pending


def weighted_roots(pending, m):
    remaining = None
    for _, weighted, need in sorted(pending, key=lambda p: sum(s for s, _ in p[1])):
        scores = Counter()
        for (slope, rhs), charge in weighted.items():
            den = m*slope
            for v in range(rhs, den, m):
                divisor = gcd(v, den)
                scores[v//divisor, den//divisor] += charge
        roots = {t for t, score in scores.items() if score >= need}
        remaining = roots if remaining is None else remaining & roots
        if len(remaining) <= 4:
            break
    return remaining


def threshold_case(task):
    threshold, state, allow_triples = task
    nodes = Counter()
    found = set()

    def point(offset, m):
        if m < 64:
            return
        labels = tuple(sorted(offset))
        if len(set(labels)) != N or (not allow_triples and has_triple(labels, m)) or not direct_valid(labels, m):
            return
        scores = [direct_loss(labels, m, a, b) for a, b in combinations(labels, 2) if 4*(b-a) % m]
        if min(scores) >= threshold:
            found.add((m, labels, min(scores)))

    def visit(offset, m, basis):
        nodes[len(basis)] += 1
        if not basis:
            point(offset, m)
            return
        invalid, data = score_geometry(tuple(basis),allow_triples)
        if any(not dot(r, offset) % m for r in invalid):
            return
        pending = score_choices(offset, m, data, threshold)
        if not pending:
            # All opposite extreme pairs are covered by flat faces. Distinct
            # flat faces cannot cross, and one charges at most four masks.
            return
        if len(basis) > 1:
            options = min(pending, key=lambda p: len(p[0]))[0]
            for row in options.values():
                for child in impose((offset, m, basis), row):
                    visit(*child)
            return
        for x, den in weighted_roots(pending, m):
            nodes[0] += 1
            common = gcd(m, den)
            modulus = m*(den//common)
            pt = tuple((a*(den//common)+b*x*(m//common)) % modulus for a,b in zip(offset,basis[0]))
            g = gcd(modulus, *pt)
            point(tuple(a//g for a in pt), modulus//g)
    visit(*state)
    return nodes, found


def triple_roots():
    """Start at 0,g,3g when every admissible pair has a 16-point face."""
    r = (2,-3,1,0,0,0,0)
    seen = set()
    states = set()
    changes = [(0,1,2,*perm) for perm in permutations(range(3,7))]
    for s in BASIC[0,2]:
        for t in BASIC[1,2]:
            key = min((tuple(s[i] for i in perm),tuple(t[i] for i in perm)) for perm in changes)
            if key in seen:
                continue
            seen.add(key)
            for o,m,b in impose_all((r,s,t)):
                v = projection(b)
                if not any(dot(f,v) == 0 and dot(f,o) % m == 0 for f in (*RIVALS,*ORDER_THREE)):
                    states.add((o,m,tuple(b)))
    return sorted(states)


def basic_case(state):
    return search_closure(state,True)


def canonical(m,labels):
    return min(tuple(sorted(u*(x-a) % m for x in labels))
               for u in range(1,m) if gcd(u,m)==1 for a in labels)


def tight_orbits(workers):
    """Separate the cases according to whether every admissible pair has a half-charge face."""
    basic = triple_roots()
    exceptional = list(no_swap_roots(16, True))
    tight = set()
    with Pool(workers) as pool:
        for _, found in pool.imap_unordered(basic_case,basic):
            tight.update((m,canonical(m,a)) for m,a in found)
        for _, found in pool.imap_unordered(threshold_case,[(16,s,True) for s in exceptional]):
            tight.update((m,canonical(m,a)) for m,a,score in found)
    binary = (0,1,3,7,15,31,63)
    assert tight == {(m,binary) for m in (124,126,127,128)}
    for m,a in tight:
        assert direct_valid(a,m)
        scores = []
        for x,y in combinations(a,2):
            if 4*(y-x) % m:
                prof = return_profile(a,m,x,y)
                charge = sum(max(0,6-l-h)*k for (l,h),k in prof.items())
                assert charge == direct_loss(a,m,x,y) == direct_loss(a,m,y,x)
                scores.append(charge)
        assert min(scores) == 16
    return sorted(tight)


def direct_modulus(m):
    counts = Counter()
    for labels in Modulus(m).orbits(N):
        if gcd(m, *labels) != 1:
            continue
        assert direct_valid(labels, m)
        check_stopped_paths(labels, m)
        pattern = has_triple(labels, m)
        scores = []
        for i,j in PAIRS:
            a,b = labels[i],labels[j]
            if not 4*(b-a) % m:
                continue
            prof = return_profile(labels, m, a, b)
            score = sum(max(0,6-l-h)*k for (l,h),k in prof.items())
            assert score == direct_loss(labels,m,a,b)
            assert score == direct_loss(labels,m,b,a)
            if not pattern:
                assert score == sum(f.charge for f in FACES[i,j] if not dot(f.row,labels) % m)
            scores.append(score)
        best = min(scores)
        assert best <= 16 and (pattern or best <= 8)
        counts[pattern,best] += 1
    return counts


def check_stopped_paths(labels, modulus):
    """Test the cyclic 5/16 refinement directly at every nonextending triple."""
    for a, b in permutations(labels, 2):
        c = (3*b - 2*a) % modulus
        if c in (a, b) or c not in labels or (b + 3*(c-b)) % modulus in labels:
            continue
        profile = return_profile(labels, modulus, b, c)
        assert all(length != 2 for length, _ in profile)
        assert 16*direct_loss(labels, modulus, b, c) <= 5*2**(len(labels)-2)


def controls():
    labels = tuple(2**i for i in range(N))
    assert direct_valid(labels, 127)
    assert min(direct_loss(labels, 127, a, b) for a,b in combinations(labels,2)) == 16
    assert not all_swaps(labels, 127)
    for subset in combinations(labels, 6):
        assert min(direct_loss(subset,127,a,b) for a,b in combinations(subset,2)) == 0
    stress = (0,16,29,54,80,156,188)
    assert direct_valid(stress,192) and not has_triple(stress,192)
    assert direct_loss(stress,192,16,29) == 20 and direct_loss(stress,192,0,156) == 0
    assert all_swaps(tuple(range(7)), 7)
    assert not direct_valid(tuple(range(7)), 7)
    assert len(RIVALS) == 1715 and all(len(fs) == 130 for fs in FACES.values())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tight", action="store_true", help="classify all orbits attaining one half")
    parser.add_argument("--threshold", type=int, choices=(5,9,13,16), help="pattern-free loss numerator to search for")
    parser.add_argument("--interval", nargs=2, type=int, metavar=("LOW", "HIGH"), help="independent fixed-modulus replay")
    parser.add_argument("--workers", type=int, choices=range(1,13), default=4)
    args = parser.parse_args()
    controls()
    print("Local families:", sorted(local_check().items()), flush=True)
    for kind in SEED_EQUATIONS:
        _, nodes, found = search_seed(kind)
        assert not found
        print(kind, "torus nodes", sorted(nodes.items()), "integer proof", sorted(integer_proof(kind).items()), flush=True)
    if args.tight:
        print("Sharp primitive orbits:",tight_orbits(args.workers),flush=True)
    if args.threshold:
        tasks = [(args.threshold,s,False) for s in no_swap_roots(args.threshold)]
        nodes, found = Counter(), set()
        with Pool(args.workers) as pool:
            for count, hits in pool.imap_unordered(threshold_case,tasks):
                nodes.update(count)
                found.update(hits)
        if args.threshold >= 9:
            assert not found
        print("Threshold", args.threshold, "roots", len(tasks), "nodes", sorted(nodes.items()), "hits", sorted(found))
    if args.interval:
        low, high = args.interval
        if not 1 <= low <= high:
            parser.error("the interval must be positive and nonempty")
        counts = Counter()
        with Pool(args.workers) as pool:
            for part in pool.imap_unordered(direct_modulus,range(low, high+1)):
                counts.update(part)
        print("Primitive valid orbits", sum(counts.values()), "by triple and minimum numerator", sorted(counts.items()))
