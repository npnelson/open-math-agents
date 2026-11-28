"""Check the support decomposition, colouring, and 19-adic construction on finite cubes."""

from itertools import combinations_with_replacement
from math import prod


def cube(axes):
    fibres = {0: [0]}
    for i, h in enumerate(axes):
        new = {a: list(words) for a, words in fibres.items()}
        for a, words in fibres.items():
            new.setdefault(a + h, []).extend(w | (1 << i) for w in words)
        fibres = new
    return fibres


def triples(points):
    return [(a, b, 2*b-a) for a in points for b in points if a < b and 2*b-a in points]


def check(axes, fibres, lines):
    masks = {a: frozenset(i for i in range(len(axes))
                          if any((w ^ words[0]) >> i & 1 for w in words))
             for a, words in fibres.items()}
    for a, b, c in lines:
        assert masks[a] < masks[b] and masks[c] < masks[b]
    # Recover the minimal relations independently from pairs of equal-valued binary words.
    supports = {u ^ v for words in fibres.values() for u in words for v in words if u != v}
    blocks = [s for s in supports if all(t & s != t for t in supports if t != s)]
    assert all(s & t == 0 for s in blocks for t in blocks if s != t)
    sizes = [s.bit_count() for s in blocks]
    free = len(axes)-sum(sizes)
    S = set(fibres)
    D = {a+b for a in S for b in S}
    assert len(S) == 2**free * prod(2**s-1 for s in sizes)
    assert len(D) == 3**free * prod(3**s-2**s for s in sizes)
    if len(set(axes)) == len(axes):
        assert 19**len(axes) <= len(D)**3


def main():
    tested = accepted = total_lines = 0
    for rank in range(1, 6):
        for axes in combinations_with_replacement(range(1, 17), rank):
            tested += 1
            fibres = cube(axes)
            lines = triples(fibres)
            if any(2*c-b in fibres for _, b, c in lines):
                continue
            check(axes, fibres, lines)
            accepted += 1
            total_lines += len(lines)
    C = set(cube((1, 7, 8)))
    D = {a+b for a in C for b in C}
    assert len(D) == 19 and {a % 19 for a in D} == set(range(19))
    for rank in (1, 2, 3):
        axes = tuple(19**j * h for j in range(rank) for h in (1, 7, 8))
        S = set(cube(axes))
        assert len(S) == 7**rank and len({a+b for a in S for b in S}) == 19**rank
        assert all(2*c-b not in S for _, b, c in triples(S))
    print(tested, "generator multisets,", accepted, "four-free cubes,", total_lines,
          "nonconstant triples. Base-19 products checked through nine generators.")


if __name__ == "__main__":
    main()
