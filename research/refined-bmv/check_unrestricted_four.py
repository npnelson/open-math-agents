"""Check the degree-five identity, commutator coefficients, and marked words.

Run python -I check_unrestricted_four.py. Uses integer arithmetic only.
The sign of the trace pairing and the limiting argument are proved in Lean.
"""

from collections import Counter
from itertools import combinations, product
from math import prod


gaps = [k for k in product(range(5), repeat=4) if sum(k) == 4]


def check_words():
    words = [
        "".join("B" if i in marks else "A" for i in range(8))
        for marks in combinations(range(8), 4)
    ]
    marked = Counter()
    for word in words:
        for i, ch in enumerate(word):
            if ch == "B":
                rotated = word[i + 1:] + word[:i + 1]
                marked[tuple(map(len, rotated[:-1].split("B")))] += 1
    assert len(words) == 70 and len(gaps) == 35
    assert marked == Counter({k: 8 for k in gaps})


def phi(a, c, b):
    return (a - c)**2 + (a + c)*b - 2*b**2


def gram(a, c, b, d):
    return (a + c)*phi(a, c, b)*phi(a, c, d)


def correction(a, c):
    return 5*a*c*(a - c)**2


def check_labels(a, b, c, d):
    u = a, b, c, d
    s = sum(u)
    # D(x^k) = x^k * sum_i (k_i + 1) x_i
    h = dh = 0
    for k in gaps:
        term = prod(x**n for x, n in zip(u, k))
        h += term
        dh += term * (s + sum(x*n for x, n in zip(u, k)))
    pairs = list(combinations(u, 2))
    f = h - 5*sum((x*y)**2 for x, y in pairs) - 5*prod(u)
    df = dh - 5*sum((x*y)**2*(s + 2*(x + y)) for x, y in pairs) - 10*s*prod(u)
    r = f - correction(a, c) - correction(b, d)
    dr = df - correction(a, c)*(s + 3*(a+c)) - correction(b, d)*(s + 3*(b+d))
    assert dr == 5*(gram(a, c, b, d) + gram(b, d, a, c))
    assert r == (
        (a-c)**4 + (b-d)**4 + (a+c)*(b+d)*sum(x*x for x in u)
        - 4*(a*a+c*c)*(b*b+d*d) + a*c*(b*b+d*d) + b*d*(a*a+c*c)
        - 4*prod(u)
    )
    assert h - r == (
        correction(a, c) + correction(b, d) + 15*((a*c)**2 + (b*d)**2)
        + 5*(a*a-b*b)*(d*d-c*c) + 5*(b*b-c*c)*(a*a-d*d) + 5*prod(u)
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    check_words()
    # Each identity has degree at most five in each of its four variables.
    for point in product(range(6), repeat=4):
        check_labels(*point)
    print("70 words, 280 marks, 35 gap patterns, 3 identities on 1296 grid points passed")
