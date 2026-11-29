"""Finite incidence checks for the uniform short-return loss bound."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd

from check_pivots import direct_loss
from search import direct_valid
from six_pivots import has_triple


def extensions(family):
    labels = sorted(set().union(*(u | v for u, v in family)))
    n = len(labels)
    signature = [tuple((i in v) - (i in u) for u, v in family) for i in labels]
    seen = set()
    for old_u in (1, 2):
        for old_v in (1, 2):
            for u0 in combinations(labels, old_u):
                u = frozenset(u0) if old_u == 2 else frozenset((*u0, n))
                for v0 in combinations(set(labels) - u, old_v):
                    v = frozenset(v0) if old_v == 2 else frozenset((*v0, n+(old_u == 1)))
                    if (v, u) in family or any(not u & z or not v & w for w, z in family):
                        continue
                    key = tuple(sorted((s, (i in v)-(i in u)) for i, s in enumerate(signature)))
                    if key not in seen:
                        seen.add(key)
                        yield u, v


def available_masks(family):
    core = sorted(set().union(*(u | v for u, v in family)))
    mask_rows = [(sum(1 << core.index(i) for i in u), sum(1 << core.index(i) for i in v)) for u, v in family]
    count = sum(all(mask & v and ~mask & u for u, v in mask_rows) for mask in range(1 << len(core)))
    return len(core), count


def new_label_enumeration():
    counts = Counter()
    def visit(family):
        if len(family) == 3:
            counts[available_masks(family)] += 1
            return
        for face in extensions(family):
            visit((*family, face))
    visit(((frozenset((0, 1)), frozenset((2, 3))),))
    return counts


def eight_bit_enumeration():
    """Fix the first face and try all labelled choices for the other two."""
    pairs = [sum(1 << i for i in indices) for indices in combinations(range(8), 2)]
    first = (3, 12)
    def compatible(left, right):
        u, v = left
        w, z = right
        return u & z and v & w and (v, u) != right
    options = [(u, v) for u in pairs for v in pairs if not u & v and compatible(first, (u, v))]
    counts = Counter()
    for second, third in combinations(options, 2):
        if not compatible(second, third):
            continue
        family = (first, second, third)
        core = first[0] | first[1] | second[0] | second[1] | third[0] | third[1]
        remaining = sum(all(m & v and ~m & u for u, v in family) for m in range(256))
        scale = 1 << (8-core.bit_count())
        assert remaining % scale == 0
        counts[core.bit_count(), remaining//scale] += 1
    return counts


def check_table():
    generated = new_label_enumeration()
    labelled = eight_bit_enumeration()
    assert generated.keys() == labelled.keys()
    for core, masks in labelled:
        if core == 4:
            # All three unordered partitions of a four-set were used.
            additional = Fraction(masks, 16)
        elif core == 5:
            # Each internal heavy face covers two core masks.
            additional = Fraction(masks + 2*(masks//2), 32)
        else:
            additional = Fraction(2*masks, 2**core)
        assert Fraction(3, 8) + additional <= Fraction(2, 3)
    print("Core size, remaining masks, labelled triples, generated triples:")
    for (n, size), count in sorted(labelled.items()):
        print(n, size, count, generated[n, size])


def controls():
    for t in range(1, 6):
        radix = 2**(2*t+5)
        modulus = radix**(t+1)
        labels = (0, 1, *(x for j in range(1, t+1) for x in (radix**j, radix**j + 2**j)))
        assert direct_valid(labels, modulus) and not has_triple(labels, modulus)
        assert 3*direct_loss(labels, modulus, 0, 1) == 2*(4**t-1)
        assert direct_loss(labels, modulus, 0, radix**t) == 0
        odd = tuple(sorted((*labels, 2**(t+1)+1)))
        if len(odd) <= 12:
            assert direct_valid(odd, modulus) and not has_triple(odd, modulus)
        assert direct_loss(odd, modulus, 0, 1) == 2*(2**(len(odd)-2))//3
        assert direct_loss(odd, modulus, 0, radix**t) == 0
    for n in range(5, 13):
        modulus = 2**n - 1
        labels = tuple(2**i for i in range(n))
        masks = 2**(n-2)
        high = 2**((n-2)//2 + 2)
        for a, b in combinations(labels, 2):
            if high*(b-a) % modulus:
                assert 3*direct_loss(labels, modulus, a, b) <= 2*masks
    stress = (0, 1, 3, 9, 19, 39)
    assert direct_valid(stress, 72) and 72//gcd(9, 72) == 8
    assert direct_loss(stress, 72, 0, 9) == 12
    binary = tuple(2**i for i in range(7))
    assert min(direct_loss(binary, 127, a, b) for a, b in combinations(binary, 2)) == 16
    for subset in combinations(binary, 6):
        assert min(direct_loss(subset, 127, a, b) for a, b in combinations(subset, 2)) == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all proof checks execute.")
    check_table()
    controls()
    print("Order, loss, and deletion controls passed.")
