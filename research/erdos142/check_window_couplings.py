"""Integer checks from the digit equation, including the two Lean witness tables."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import re

from check_crossing_matchings import TRANSITIONS


def check_digit_sums(n):
    uniform = Counter(sum(u) for u in product((-1, 0, 1), repeat=n))
    masses = Counter()
    for initial in range(2):
        middles = set()
        for u in product((-1, 0, 1), repeat=n):
            e, bx, bz, y, last = initial, 0, 0, 0, None
            lo = hi = 0
            for i, a in enumerate(u):
                t = (int(a < 0) if a else e)
                x, z = a, a+t-e
                if i == n-1:
                    if a == 0 and initial == (int(last < 0) if last is not None else 0):
                        x, z = (1, -1) if initial else (-1, 1)
                    if a == -1 and last == 1 and initial == 1:
                        x, z = 0, -1
                (b,) = [b for b in range(3) if (x+1, z+1, t) in TRANSITIONS[e, b]]
                e, bx, bz, y = t, bx+x, bz+z, 3*y+b
                lo, hi = min(lo, bx-bz), max(hi, bx-bz)
                if a:
                    last = a
            assert hi-lo <= 2
            middles.add(y)
            masses.update((bx, bz))
        assert len(middles) == 3**n
    assert masses == {b: 4*count for b, count in uniform.items()}


def paths(n, initial):
    level = [(0, 0, 0, initial, 0, 0, 0)]
    for _ in range(n):
        level = [(3*a+x, 3*b+y, 3*c+z, t, d+x-z, min(lo, d+x-z), max(hi, d+x-z))
                 for a, b, c, e, d, lo, hi in level for y in range(3)
                 for x, z, t in TRANSITIONS[e, y]]
    return level


def check_five():
    special = {8,35,72,89,153,170,207,234}
    neighbours = []
    for initial in range(2):
        candidates = paths(5, initial)
        reachable = {y for x,y,z,_,_,lo,hi in candidates
                     if hi-lo <= 2 and (x in special or z in special)}
        assert len(reachable) == 14
        for x,y,z,_,_,lo,hi in candidates:
            assert (x in special)+(z in special) <= (y in reachable)+2*(hi-lo >= 3)
        neighbours.append(reachable)
    assert neighbours[1] == {242-y for y in neighbours[0]}
    assert len(neighbours[0] | neighbours[1]) == 18
    assert (Fraction(1561,1560)*(729-Fraction(24,51)) <= Fraction(728999,1000)
            and Fraction(1560,1561)**2*(729+Fraction(46,50)) <= Fraction(728999,1000))


def check_witness(n, name):
    source = Path(__file__).with_name("RadixWindowSharpness.lean").read_text(encoding="utf-8")
    table = re.search(rf"private def {name}Rows : List ℕ :=\s*\[([\d,\s]+)\]", source).group(1)
    rows = [(0,0,2),(1,0,1),(2,0,0),(0,2,1),(1,2,0),(2,1,2)]
    marginals = [Counter() for _ in range(3)]
    conditional = defaultdict(Counter)
    cross_hits = Counter()
    positions = [(i,j) for j in range(n) for i in range(j)]
    def guesses(digit):
        return (0,2) if digit == 1 else (digit,digit)
    wide = 0
    for k in map(int, table.split(",")):
        for initial, swap in product(range(2), repeat=2):
            e, index, x, y, z, d, lo, hi = initial, k, 0, 0, 0, 0, 0, 0
            left, right = [], []
            for _ in range(n):
                index, j = divmod(index, 6)
                a,b,c = rows[j]
                if e:
                    a,b,c = 2-a,2-b,2-c
                if swap:
                    a,c = c,a
                (e,) = [t for X,Z,t in TRANSITIONS[e,b] if (a,c)==(X,Z)]
                x,y,z,d = 3*x+a,3*y+b,3*z+c,d+a-c
                left.append(a)
                right.append(c)
                lo,hi = min(lo,d),max(hi,d)
            assert index == 0
            for counts, value in zip(marginals, (x,y,z)):
                counts[value] += 1
            conditional[initial][y] += 1
            wide += hi-lo >= 3
            for i,j in positions:
                cross_hits[i,j] += guesses(left[i]).count(right[j]) + guesses(right[i]).count(left[j])
    assert all(counts == {v:8 for v in range(3**n)} for counts in marginals)
    assert all(conditional[e] == {v:4 for v in range(3**n)} for e in range(2))
    assert wide == (0 if n == 4 else 8)
    for i,j in positions:
        assert Fraction(cross_hits[i,j], 4*8*3**n) == Fraction(1,3) + Fraction(1,4*3**(j-i))
    print(f"rank {n}: {8*3**n} equally weighted records, {wide} exceptions")


def check_overlap():
    """A six-digit dual for two overlapping five-digit windows."""
    classes = [
        [50,52,53,73,74,75,76,77,78,79,80],
        [17,23,44,62,98,104,116,219,225,260,266],
        [8,24,25,26,35,72,89,105,106,107,153,170,207,216,217,218,234,
         251,267,268,269,278,315,332],
    ]
    price = dict((v, p) for p, group in enumerate(classes, 1) for a in group for v in (a,728-a))
    digits = list(product(range(3), repeat=6))
    for e in range(2):
        charge = {}
        for x,y,z,*_ in paths(6, e):
            d = [0]
            for a,b in zip(digits[x], digits[z]):
                d.append(d[-1]+a-b)
            cost = sum(max(window)-min(window) >= 3 for window in (d[:6], d[1:]))
            value = price.get(x, 0)+price.get(z, 0)-3*cost
            charge[y] = max(charge.get(y, -6), value)
        assert len(charge) == 729
        assert 2*sum(price.values()) - sum(charge.values()) == 39
    print("both carries, 93,312 six-digit paths: overlap lower bound 13/729")


def check_prediction(n):
    def forecast(history):
        return (2+sum((i+1)*d for i,d in enumerate(reversed(history))))%3

    for initial in range(2):
        level = [(initial, (), (), (), (), 1)]
        for _ in range(n):
            nxt = []
            for e,x,y,z,mask,weight in level:
                b = forecast(z)
                t = 2-b if e else b
                multiplicity = {(0,0,2):2-t,(1,0,1):t,(2,0,0):0,
                                (0,2,1):t,(1,2,0):2-t,(2,1,2):2}
                for d in range(3):
                    for a,c,end in TRANSITIONS[e,d]:
                        row = (2-a,2-d,2-c) if e else (a,d,c)
                        m = multiplicity[row]
                        if m:
                            nxt.append((end,x+(a,),y+(d,),z+(c,),mask+(c==b,),weight*m))
            level = nxt
        X,Y,H = Counter(),Counter(),Counter()
        for _,x,y,_,mask,w in level:
            X[x] += w
            Y[y] += w
            H[mask] += w
        assert X == Y == {v:2**n for v in product(range(3),repeat=n)}
        assert H == {v:2**n*2**v.count(False) for v in product((True,False),repeat=n)}
    print(f"rank {n}: full left and middle words and every adaptive hit pattern verified")


if __name__ == "__main__":
    for rank in range(9):
        check_digit_sums(rank)
    print("ranks 0 through 8: exact digit-sum and conditional middle marginals")
    check_five()
    print("all 15,552 five-digit paths: eight endpoint words, fourteen middle neighbours per carry")
    check_witness(4, "four")
    check_witness(5, "five")
    check_overlap()
    check_prediction(6)
